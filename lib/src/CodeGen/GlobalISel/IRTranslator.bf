// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/GlobalISel/IRTranslator.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Turns the IR of a function into generic machine instructions, one instruction after the other.
class IRTranslator
{
	/// What this may ask about the function. Without optimization, there are no aliases and no probabilities.
	public struct Analyses
	{
		public TargetLibraryInfo mLibrary;
		public AssumptionCache mAssumptions;
		public AAResults mAliases;
		public BranchProbabilityInfo mProbabilities;
		public SSPLayoutInfo mStackProtector;
	}

	struct BlockEdge : IHashable
	{
		public BasicBlock mFrom, mTo;

		public this(BasicBlock from, BasicBlock to)
		{
			mFrom = from;
			mTo = to;
		}

		public int GetHashCode() => (int)Internal.UnsafeCastToPtr(mFrom) * 31 + (int)Internal.UnsafeCastToPtr(mTo);
		public static bool operator==(Self a, Self b) => (a.mFrom == b.mFrom) && (a.mTo == b.mTo);
	}

	/// Generic instructions for a PHI node, which get their operands at the end.
	class PendingPHI
	{
		public PHINode mSource;
		public List<MachineInstr> mParts = new .() ~ delete _;
	}

	readonly MachineFunction mMF;
	readonly IRFunction mSource;
	readonly MachineRegisterInfo mRegInfo;
	readonly DataLayout mLayout;
	readonly TargetLowering mTLI;
	readonly CallLowering mCallLowering;
	Analyses mAnalyses;
	/// Decides about lowerings that cost more time.
	bool mOptimizes;

	/// The registers of each value, one for each part of an aggregate, and the offsets of the parts for each type.
	Dictionary<Value, List<Register>> mRegisters = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<IRType, List<uint64>> mOffsets = new .() ~ DeleteDictionaryAndValues!(_);
	Dictionary<AllocaInst, int> mFrameIndices = new .() ~ delete _;
	List<PendingPHI> mPendingPHIs = new .() ~ DeleteContainerAndItems!(_);
	/// Blocks from which control gets to a successor, if the block of the IR became several ones.
	Dictionary<BlockEdge, List<MachineBasicBlock>> mMachinePredecessors = new .() ~ DeleteDictionaryAndValues!(_);

	/// For the current instruction, and for the constants and arguments in the first block.
	CSEMIRBuilder mBuilder = new .() ~ delete _;
	CSEMIRBuilder mEntryBuilder = new .() ~ delete _;
	FunctionLoweringInfo mFuncInfo = new .() ~ delete _;
	SwitchLowering mSwitch ~ delete _;
	SwiftErrorValueTracking mSwiftError ~ delete _;
	StackProtectorDescriptor mStackCheck;
	/// The block ended with a tail call, so what follows needs no code.
	bool mHasTailCall;

	this(MachineFunction func, Analyses analyses)
	{
		mMF = func;
		mSource = func.mSource;
		mRegInfo = func.mRegInfo;
		mLayout = func.DataLayout;
		mTLI = func.mSubtarget.TargetLowering;
		mCallLowering = func.mSubtarget.CallLowering;
		mAnalyses = analyses;
		mOptimizes = (func.TargetMachine.mOptLevel != .None) && !mSource.HasFnAttribute(.OptimizeNone);
		if (!mOptimizes)
		{
			mAnalyses.mAliases = null;
			mAnalyses.mProbabilities = null;
		}
		mBuilder.SetMF(func);
		mEntryBuilder.SetMF(func);
		mFuncInfo.mMF = func;
		mFuncInfo.mFunc = mSource;
		mFuncInfo.mTLI = mTLI;
		mFuncInfo.mBPI = mAnalyses.mProbabilities;
		mFuncInfo.mCanLowerReturn = mCallLowering.CheckReturnTypeForCallConv(func);
		mSwitch = new .(mFuncInfo);
		mSwitch.mAddSuccessor = new (source, dest, probability) => AddSuccessor(source, dest, probability);
		mSwiftError = new .(func, mTLI);
	}

	/// Leaves the function with the property FailedISel if something is not supported.
	public static void Run(MachineFunction func, Analyses analyses)
	{
		let translator = scope IRTranslator(func, analyses);
		// The instructions of the entry block are new, so nothing is recorded at the start.
		let shares = sCSE ?? true;
		let info = shares ? scope:: GISelCSEInfo(func, GISelCSEInfo.IsFullFor(func.TargetMachine.mOptLevel)) : null;
		translator.mBuilder.mCSEInfo = info;
		translator.mEntryBuilder.mCSEInfo = info;
		let observer = func.mObserver;
		if (info != null)
			func.mObserver = info;
		translator.Run();
		func.mObserver = observer;
	}

	/// -enable-cse-in-irtranslator, or null.
	public static bool? sCSE;

	void Fail(StringView what, StringView name = default)
	{
		GISel.ReportFailure(mMF, name.IsEmpty ? what : scope $"{what}: {name}");
	}

	void Run()
	{
		// Setup a separate basic-block for the arguments and constants
		let entry = mMF.AddBlock(null);
		mEntryBuilder.SetMBB(entry);
		mSwiftError.CreateEntries(mSource.mFirst.FirstNonPHI.DebugLoc);
		bool hasMustTail = false;
		// Create all blocks, in IR order, to preserve the layout.
		for (let block in mSource.Blocks)
		{
			let machineBlock = mMF.AddBlock(block);
			mFuncInfo.SetBlock(block, machineBlock);
			for (let use in block.Uses)
			{
				if ((use.mUser is BlockAddress) && use.mUser.HasUses)
					machineBlock.mAddressTakenSource = block;
			}
			if (mSource.FunctionType.mVarArg && !hasMustTail)
			{
				for (var inst = block.mLast; inst != null; inst = inst.mPrev)
				{
					let call = inst as CallBase;
					if ((call != null) && call.IsMustTailCall)
					{
						hasMustTail = true;
						break;
					}
				}
			}
		}
		mMF.mFrame.mHasMustTailInVarArgFunc = hasMustTail;
		// Make our arguments/constants entry block fallthrough to the IR entry block.
		entry.AddSuccessor(GetBlock(mSource.mFirst));

		// Lower the actual args into this basic block.
		let args = scope List<List<Register>>();
		for (let arg in mSource.mArgs)
		{
			// Don't handle zero sized types.
			if (mLayout.StoreSize(arg.mType) == 0)
				continue;
			let registers = GetRegisters(arg);
			args.Add(registers);
			if (arg.HasAttribute(.SwiftError))
				mSwiftError.SetCurrent(entry, mSwiftError.mArgument, registers[0]);
		}
		if (!mCallLowering.LowerFormalArguments(mEntryBuilder, mSource, args, mFuncInfo.mCanLowerReturn, ref mFuncInfo.mDemoteRegister))
		{
			Fail("unable to lower arguments", mSource.FunctionType.ToString(.. scope .()));
			return;
		}

		// Need to visit defs before uses when translating instructions.
		let order = scope List<BasicBlock>();
		GraphUtils.GetReversePostOrder(mSource.mFirst, order);
		for (let block in order)
		{
			let machineBlock = GetBlock(block);
			// Set the insertion point of all the following translations to the end of this basic block.
			mBuilder.SetMBB(machineBlock);
			mHasTailCall = false;
			// If we translated a tail call in the last step, then we know everything after the call is either a return,
			// or something that is handled by the call itself. (E.g. a lifetime marker or assume intrinsic.)
			for (var inst = block.mFirst; (inst != null) && !mHasTailCall; inst = inst.mNext)
			{
				TranslateDebugRecords(inst);
				if (Translate(inst))
				{
					if (mMF.Has(.FailedISel))
						return;
					continue;
				}
				Fail("unable to translate instruction", inst.mOpcode.Name);
				return;
			}
			if (!FinalizeBlock(block, machineBlock))
			{
				Fail("unable to translate basic block");
				return;
			}
			if (mMF.Has(.FailedISel))
				return;
		}
		FinishPendingPHIs();
		if (mMF.Has(.FailedISel))
			return;
		mSwiftError.Propagate();

		// Merge the argument lowering and constants block with its single successor, the LLVM-IR entry block.
		// We want the basic block to be maximal.
		let newEntry = entry.mSuccessors[0];
		newEntry.Splice(newEntry.mFirst, entry);
		// Update the live-in information for the new entry block.
		newEntry.mLiveIns.AddRange(entry.mLiveIns);
		newEntry.SortUniqueLiveIns();
		entry.RemoveSuccessor(newEntry);
		mMF.EraseBlock(entry);
		mAnalyses.mStackProtector?.CopyToFrame(mMF.mFrame);
	}

	// Registers of values

	MachineBasicBlock GetBlock(BasicBlock block) => mFuncInfo.GetBlock(block);

	LLT TypeOf(IRType type) => GISel.GetLLTForType(type, mLayout);
	LLT PointerType => TypeOf(mSource.Context.GetPointer(0));

	/// Where the parts of a value of a type are.
	List<uint64> GetOffsets(IRType type)
	{
		if (mOffsets.TryAdd(type, ?, let place))
		{
			*place = new .();
			CodeGenAnalysis.ComputeValueTypes(mLayout, type, scope .(), *place);
		}
		return *place;
	}

	/// The list of a value, which may be empty.
	List<Register> GetList(Value value)
	{
		if (mRegisters.TryAdd(value, ?, let place))
			*place = new .();
		return *place;
	}

	/// Makes room for registers that the caller fills in.
	List<Register> AllocateRegisters(Value value)
	{
		if (mRegisters.TryGetValue(value, let known))
			return known;
		let list = GetList(value);
		for (int i < GetOffsets(value.mType).Count)
			list.Add(.None);
		return list;
	}

	/// The registers of a value. Constants get their instructions in the entry block at the first use.
	List<Register> GetRegisters(Value value)
	{
		if (mRegisters.TryGetValue(value, let known))
			return known;
		let list = GetList(value);
		if (value.mType.IsVoid)
			return list;
		let types = scope List<IRType>();
		CodeGenAnalysis.ComputeValueTypes(mLayout, value.mType, types);
		let constant = value as Constant;
		if (constant == null)
		{
			for (let type in types)
				list.Add(mRegInfo.CreateGeneric(TypeOf(type)));
			return list;
		}
		if (value.mType.IsAggregate)
		{
			// UndefValue, ConstantAggregateZero
			let count = value.mType.IsStruct ? value.mType.mContained.Count : (int)value.mType.NumElements;
			for (int i < count)
				list.AddRange(GetRegisters(constant.GetElement(i)));
			return list;
		}
		list.Add(mRegInfo.CreateGeneric(TypeOf(types[0])));
		if (!Translate(constant, list[0]))
			Fail("unable to translate constant", value.mType.ToString(.. scope .()));
		return list;
	}

	/// The register of a value that has a single part. Values without parts get none.
	Register GetRegister(Value value)
	{
		let registers = GetRegisters(value);
		return registers.IsEmpty ? .None : registers[0];
	}

	int GetFrameIndex(AllocaInst alloca)
	{
		if (mFrameIndices.TryGetValue(alloca, let known))
			return known;
		// Always allocate at least one byte.
		let size = Math.Max(mLayout.AllocSize(alloca.mAllocatedType) * ((ConstantInt)alloca.GetOperand(0)).ZExtValue, 1);
		let index = mMF.mFrame.CreateObject((.)size, alloca.mAlign, false, alloca);
		mFrameIndices[alloca] = index;
		return index;
	}

	void AddMachinePredecessor(BasicBlock from, BasicBlock to, MachineBasicBlock added)
	{
		if (mMachinePredecessors.TryAdd(BlockEdge(from, to), ?, let place))
			*place = new .();
		(*place).Add(added);
	}

	static MachineInstr.Flags FlagsOf(User user) => (user is Instruction) ? GISel.CopyFlags((Instruction)user) : .None;

	/// BF16 cannot currently be represented by LLT, to avoid miscompiles we prevent any instructions using them.
	static bool ContainsBF16(User user)
	{
		if (user.mType.ScalarType.mKind == .BFloat)
			return true;
		for (int i < user.NumOperands)
		{
			if (user.GetOperand(i).mType.ScalarType.mKind == .BFloat)
				return true;
		}
		return false;
	}

	// Constants

	/// Gives a register the value of a constant, with instructions in the entry block.
	bool Translate(Constant constant, Register register)
	{
		// We only emit constants into the entry block from here. To prevent jumpy debug behaviour remove debug line.
		if (mBuilder.mDebugLoc != null)
			mEntryBuilder.mDebugLoc = null;
		if (let integer = constant as ConstantInt)
			mEntryBuilder.BuildConstant(register, integer);
		else if (let number = constant as ConstantFP)
			mEntryBuilder.BuildFConstant(register, number);
		else if (constant is UndefValue)
			mEntryBuilder.BuildUndef(register);
		else if (constant is ConstantPointerNull)
			mEntryBuilder.BuildConstant(register, 0);
		else if (let global = constant as GlobalValue)
			mEntryBuilder.BuildGlobalValue(register, global);
		else if (let expression = constant as ConstantExpr)
			return TranslateUser(expression.mOpcode, expression, mEntryBuilder);
		else if (let address = constant as BlockAddress)
			mEntryBuilder.BuildBlockAddress(register, address);
		else if (constant.mType.IsVector)
		{
			let splat = constant.mType.IsScalableVector ? constant.SplatValue : null;
			if (splat != null)
			{
				mEntryBuilder.BuildSplatVector(register, GetRegister(splat));
				return true;
			}
			if (constant.mType.IsScalableVector)
				return false;
			let count = (int)constant.mType.NumElements;
			// Return the scalar if it is a <1 x Ty> vector.
			if (count == 1)
				return TranslateCopy(constant, constant.GetElement(0), mEntryBuilder);
			let parts = scope List<Register>();
			for (int i < count)
				parts.Add(GetRegister(constant.GetElement(i)));
			mEntryBuilder.BuildBuildVector(register, parts);
		}
		else
			return false;
		return true;
	}

	// Instructions

	bool Translate(Instruction inst)
	{
		mBuilder.mDebugLoc = inst.DebugLoc;
		mBuilder.mPCSections = inst.GetMetadata((.)MDKind.PCSections);
		mBuilder.mMMRA = inst.GetMetadata((.)MDKind.MMRA);
		switch (inst.mOpcode)
		{
		case .Ret: return TranslateRet(inst);
		case .Br: return TranslateBr(inst);
		case .Switch: return TranslateSwitch(inst);
		case .IndirectBr: return TranslateIndirectBr(inst);
		case .Invoke: return TranslateInvoke((CallBase)inst);
		case .Unreachable:
			if (SelectionDAGBuilder.ShouldLowerToTrap(inst, mMF.TargetMachine.mOptions))
				mBuilder.BuildTrap();
			return true;
		case .CallBr: return TranslateCallBr((CallBase)inst);
		case .Alloca: return TranslateAlloca((AllocaInst)inst);
		case .Load: return TranslateLoad((MemoryInst)inst);
		case .Store: return TranslateStore((MemoryInst)inst);
		case .Fence:
			let fence = (MemoryInst)inst;
			// The numbers of upstream leave out that of consume.
			let orderings = int[?](0, 1, 2, 4, 5, 6, 7);
			mBuilder.BuildFence(orderings[(int)fence.mOrdering], SyncScopeID(fence.mSyncScope));
			return true;
		case .AtomicCmpXchg: return TranslateCmpXchg((MemoryInst)inst);
		case .AtomicRMW: return TranslateAtomicRMW((MemoryInst)inst);
		case .PHI:
			let pending = new PendingPHI() { mSource = (PHINode)inst };
			mPendingPHIs.Add(pending);
			for (let register in GetRegisters(inst))
				pending.mParts.Add(mBuilder.BuildInstr(TargetOpcode.G_PHI, register, Span<SrcOp>()));
			return true;
		case .Call: return TranslateCall((CallBase)inst);
		case .VAArg:
			// FIXME: We may need more info about the type. Because of how LLT works, we're completely discarding the i64/double distinction here.
			let list = GetRegister(inst.GetOperand(0));
			mBuilder.BuildInstr(TargetOpcode.G_VAARG, GetRegister(inst), list, mLayout.ABIAlign(inst.mType));
			return true;
		case .LandingPad: return TranslateLandingPad((LandingPadInst)inst);
		default: return TranslateUser(inst.mOpcode, inst, mBuilder);
		}
	}

	/// What is possible for instructions and for constant expressions.
	bool TranslateUser(Opcode opcode, User user, MachineIRBuilder builder)
	{
		switch (opcode)
		{
		case .FNeg: return TranslateUnary(TargetOpcode.G_FNEG, user, builder);
		case .Add: return TranslateBinary(TargetOpcode.G_ADD, user, builder);
		case .FAdd: return TranslateBinary(TargetOpcode.G_FADD, user, builder);
		case .Sub: return TranslateBinary(TargetOpcode.G_SUB, user, builder);
		case .FSub: return TranslateBinary(TargetOpcode.G_FSUB, user, builder);
		case .Mul: return TranslateBinary(TargetOpcode.G_MUL, user, builder);
		case .FMul: return TranslateBinary(TargetOpcode.G_FMUL, user, builder);
		case .UDiv: return TranslateBinary(TargetOpcode.G_UDIV, user, builder);
		case .SDiv: return TranslateBinary(TargetOpcode.G_SDIV, user, builder);
		case .FDiv: return TranslateBinary(TargetOpcode.G_FDIV, user, builder);
		case .URem: return TranslateBinary(TargetOpcode.G_UREM, user, builder);
		case .SRem: return TranslateBinary(TargetOpcode.G_SREM, user, builder);
		case .FRem: return TranslateBinary(TargetOpcode.G_FREM, user, builder);
		case .Shl: return TranslateBinary(TargetOpcode.G_SHL, user, builder);
		case .LShr: return TranslateBinary(TargetOpcode.G_LSHR, user, builder);
		case .AShr: return TranslateBinary(TargetOpcode.G_ASHR, user, builder);
		case .And: return TranslateBinary(TargetOpcode.G_AND, user, builder);
		case .Or: return TranslateBinary(TargetOpcode.G_OR, user, builder);
		case .Xor: return TranslateBinary(TargetOpcode.G_XOR, user, builder);
		case .Trunc: return TranslateUnary(TargetOpcode.G_TRUNC, user, builder);
		case .ZExt: return TranslateUnary(TargetOpcode.G_ZEXT, user, builder);
		case .SExt: return TranslateUnary(TargetOpcode.G_SEXT, user, builder);
		case .FPToUI: return TranslateUnary(TargetOpcode.G_FPTOUI, user, builder);
		case .FPToSI: return TranslateUnary(TargetOpcode.G_FPTOSI, user, builder);
		case .UIToFP: return TranslateUnary(TargetOpcode.G_UITOFP, user, builder);
		case .SIToFP: return TranslateUnary(TargetOpcode.G_SITOFP, user, builder);
		case .FPTrunc: return TranslateUnary(TargetOpcode.G_FPTRUNC, user, builder);
		case .FPExt: return TranslateUnary(TargetOpcode.G_FPEXT, user, builder);
		case .PtrToInt, .PtrToAddr: return TranslateUnary(TargetOpcode.G_PTRTOINT, user, builder);
		case .IntToPtr: return TranslateUnary(TargetOpcode.G_INTTOPTR, user, builder);
		case .AddrSpaceCast: return TranslateUnary(TargetOpcode.G_ADDRSPACE_CAST, user, builder);
		case .BitCast:
			// If we're bitcasting to the source type, we can reuse the source vreg.
			let source = user.GetOperand(0);
			if (TypeOf(source.mType) != TypeOf(user.mType))
				return TranslateUnary(TargetOpcode.G_BITCAST, user, builder);
			// If the source is a ConstantInt then it was probably created by ConstantHoisting and we should leave it alone.
			return (source is ConstantInt) ? TranslateUnary(TargetOpcode.G_CONSTANT_FOLD_BARRIER, user, builder) : TranslateCopy(user, source, builder);
		case .GetElementPtr: return TranslateGEP(user, builder);
		case .ICmp, .FCmp: return TranslateCompare((CmpInst)user, builder);
		case .Select:
			let test = GetRegister(user.GetOperand(0));
			let results = GetRegisters(user);
			let trueRegisters = GetRegisters(user.GetOperand(1));
			let falseRegisters = GetRegisters(user.GetOperand(2));
			for (int i < results.Count)
				builder.BuildSelect(results[i], test, trueRegisters[i], falseRegisters[i], FlagsOf(user));
			return true;
		case .ExtractElement: return TranslateExtractElement(user, builder);
		case .InsertElement: return TranslateInsertElement(user, builder);
		case .ShuffleVector: return TranslateShuffleVector(user, builder);
		case .ExtractValue:
			let aggregate = user.GetOperand(0);
			let offset = GetIndexOffset((ValueIndexInst)user);
			let sources = GetRegisters(aggregate);
			let offsets = GetOffsets(aggregate.mType);
			int index = 0;
			while ((index < offsets.Count) && (offsets[index] < offset))
				index++;
			for (var register in ref AllocateRegisters(user))
				register = sources[index++];
			return true;
		case .InsertValue:
			let start = GetIndexOffset((ValueIndexInst)user);
			let places = AllocateRegisters(user);
			let placeOffsets = GetOffsets(user.mType);
			let old = GetRegisters(user.GetOperand(0));
			let inserted = GetRegisters(user.GetOperand(1));
			int next = 0;
			for (int i < places.Count)
				places[i] = ((placeOffsets[i] >= start) && (next < inserted.Count)) ? inserted[next++] : old[i];
			return true;
		case .Freeze:
			let frozen = GetRegisters(user);
			let unfrozen = GetRegisters(user.GetOperand(0));
			for (int i < frozen.Count)
				builder.BuildFreeze(frozen[i], unfrozen[i]);
			return true;
		default: return false;
		}
	}

	bool TranslateBinary(int32 opcode, User user, MachineIRBuilder builder)
	{
		if (ContainsBF16(user))
			return false;
		let left = GetRegister(user.GetOperand(0));
		let right = GetRegister(user.GetOperand(1));
		builder.BuildInstr(opcode, GetRegister(user), left, right, FlagsOf(user));
		return true;
	}

	bool TranslateUnary(int32 opcode, User user, MachineIRBuilder builder)
	{
		if (ContainsBF16(user))
			return false;
		let source = GetRegister(user.GetOperand(0));
		builder.BuildInstr(opcode, GetRegister(user), source, FlagsOf(user));
		return true;
	}

	bool TranslateCompare(CmpInst compare, MachineIRBuilder builder)
	{
		if (ContainsBF16(compare))
			return false;
		let left = GetRegister(compare.GetOperand(0));
		let right = GetRegister(compare.GetOperand(1));
		let result = GetRegister(compare);
		let flags = FlagsOf(compare);
		let predicate = compare.mPredicate;
		if (predicate.IsInt)
			builder.BuildICmp(predicate, result, left, right, flags);
		else if (predicate == .FFalse)
			builder.BuildCopy(result, GetRegister(compare.Context.GetNull(compare.mType)));
		else if (predicate == .FTrue)
			builder.BuildCopy(result, GetRegister(Constant.AllOnesValue(compare.mType)));
		else
			builder.BuildFCmp(predicate, result, left, right, flags);
		return true;
	}

	/// Makes a value the same as another one.
	bool TranslateCopy(Value user, Value value, MachineIRBuilder builder)
	{
		let source = GetRegister(value);
		let registers = GetList(user);
		if (registers.IsEmpty)
			registers.Add(source);
		else
			// If we already assigned a vreg for this instruction, we can't change that.
			// Emit a copy to satisfy the users we already emitted.
			builder.BuildCopy(registers[0], source);
		return true;
	}

	uint64 GetIndexOffset(ValueIndexInst inst)
	{
		uint64 offset = 0;
		var type = inst.GetOperand(0).mType;
		for (let index in inst.mIndices)
		{
			if (type.IsStruct)
			{
				offset += mLayout.GetStructLayout(type).mOffsets[(int)index];
				type = type.mContained[(int)index];
			}
			else
			{
				type = type.ElementType;
				offset += mLayout.AllocSize(type) * index;
			}
		}
		return offset;
	}

	bool TranslateGEP(User user, MachineIRBuilder builder)
	{
		let pointer = user.GetOperand(0);
		var base_ = GetRegister(pointer);
		var pointerIRType = pointer.mType;
		var pointerType = TypeOf(pointerIRType);
		var offsetIRType = mLayout.GetAddressType(pointerIRType);
		var offsetType = TypeOf(offsetIRType);
		// Each PtrAdd generated to implement the GEP inherits its nuw, nusw, inbounds flags.
		let flags = FlagsOf(user);
		// For nusw/inbounds GEP with an offset that is nonnegative when interpreted as signed, assume there is no unsigned overflow.
		MachineInstr.Flags FlagsFor(int64 constant) => ((constant >= 0) && flags.HasFlag(.NoUSWrap)) ? (flags | .NoUWrap) : flags;

		// Normalize Vector GEP - all scalar operands should be converted to the splat vector.
		// We don't produce 1 x N vectors; those are treated as scalars.
		let width = user.mType.IsVector ? (int)user.mType.NumElements : 0;
		let isVector = width > 1;
		if (isVector && !pointerType.IsVector)
		{
			base_ = builder.BuildSplatBuildVector(LLT.Vector(width, pointerType), base_)[0].Reg;
			pointerIRType = user.Context.GetVector(pointerIRType, (.)width);
			pointerType = TypeOf(pointerIRType);
			offsetIRType = mLayout.GetAddressType(pointerIRType);
			offsetType = TypeOf(offsetIRType);
		}

		int64 offset = 0;
		var iterator = GepTypeIterator(user, 1);
		for (int i = 1; i < user.NumOperands; i++)
		{
			defer { iterator.Next(); }
			let index = user.GetOperand(i);
			if (iterator.IsStruct)
			{
				let field = (index as ConstantInt) ?? (ConstantInt)((Constant)index).SplatValue;
				offset += (int64)mLayout.GetStructLayout(iterator.StructType).mOffsets[(int)field.ZExtValue];
				continue;
			}
			let elementSize = (uint64)iterator.GetSequentialElementStride(mLayout);
			// If this is a scalar constant or a splat vector of constants, handle it quickly.
			let constant = index as ConstantInt;
			if ((constant != null) && (constant.mValue.SignificantBits <= 64))
			{
				offset += (int64)(elementSize &* (uint64)constant.SExtValue);
				continue;
			}
			if (offset != 0)
			{
				let offsetConstant = builder.BuildConstant(offsetType, offset);
				base_ = builder.BuildPtrAdd(pointerType, base_, offsetConstant, FlagsFor(offset))[0].Reg;
				offset = 0;
			}
			var indexRegister = GetRegister(index);
			let indexType = mRegInfo.GetType(indexRegister);
			if (indexType != offsetType)
			{
				if (!indexType.IsVector && isVector)
					indexRegister = builder.BuildSplatBuildVector(offsetType.ChangeElement(indexType), indexRegister)[0].Reg;
				indexRegister = builder.BuildSExtOrTrunc(offsetType, indexRegister)[0].Reg;
			}
			// N = N + Idx * ElementSize;
			// Avoid doing it for ElementSize of 1.
			var scaled = indexRegister;
			if (elementSize != 1)
			{
				let sizeConstant = builder.BuildConstant(offsetType, (int64)elementSize);
				// The multiplication is NUW if the GEP is NUW and NSW if the GEP is NUSW.
				var scaleFlags = flags & .NoUWrap;
				if (flags.HasFlag(.NoUSWrap))
					scaleFlags |= .NoSWrap;
				scaled = builder.BuildMul(offsetType, indexRegister, sizeConstant, scaleFlags)[0].Reg;
			}
			base_ = builder.BuildPtrAdd(pointerType, base_, scaled, flags)[0].Reg;
		}
		if (offset != 0)
		{
			let offsetConstant = builder.BuildConstant(offsetType, offset);
			builder.BuildPtrAdd(GetRegister(user), base_, offsetConstant, FlagsFor(offset));
			return true;
		}
		builder.BuildCopy(GetRegister(user), base_);
		return true;
	}

	// Vectors

	/// The register of an index with the width that the target wants.
	Register GetVectorIndex(Value index, MachineIRBuilder builder)
	{
		let width = mTLI.GetVectorIdxWidth(mLayout);
		if (let constant = index as ConstantInt)
			return GetRegister((constant.mValue.Width != width) ? ConstantInt.Get(index.Context, constant.mValue.ZExtOrTrunc(width)) : constant);
		let register = GetRegister(index);
		return (mRegInfo.GetType(register).Bits != width) ? builder.BuildZExtOrTrunc(LLT.Scalar(width), register)[0].Reg : register;
	}

	static bool IsSingle(IRType type) => type.IsFixedVector && (type.NumElements == 1);

	bool TranslateInsertElement(User user, MachineIRBuilder builder)
	{
		// If it is a <1 x Ty> vector, use the scalar as it is not a legal vector type in LLT.
		if (IsSingle(user.mType))
			return TranslateCopy(user, user.GetOperand(1), builder);
		let result = GetRegister(user);
		let vector = GetRegister(user.GetOperand(0));
		let element = GetRegister(user.GetOperand(1));
		builder.BuildInsertVectorElement(result, vector, element, GetVectorIndex(user.GetOperand(2), builder));
		return true;
	}

	bool TranslateExtractElement(User user, MachineIRBuilder builder)
	{
		if (IsSingle(user.GetOperand(0).mType))
			return TranslateCopy(user, user.GetOperand(0), builder);
		let result = GetRegister(user);
		let vector = GetRegister(user.GetOperand(0));
		builder.BuildExtractVectorElement(result, vector, GetVectorIndex(user.GetOperand(1), builder));
		return true;
	}

	/// llvm.vector.insert
	bool TranslateInsertVector(CallBase call, MachineIRBuilder builder)
	{
		let whole = call.GetOperand(0), part = call.GetOperand(1);
		let index = (ConstantInt)call.GetOperand(2);
		if (whole.mType.IsScalableVector)
			return false;
		let result = GetRegister(call);
		let vector = GetRegister(whole);
		let element = GetRegister(part);
		// If it is a <1 x Ty> vector, we have to use other means.
		if (IsSingle(part.mType))
		{
			if (IsSingle(whole.mType))
				return TranslateCopy(call, whole, builder);
			builder.BuildInsertVectorElement(result, vector, element, GetVectorIndex(index, builder));
			return true;
		}
		builder.BuildInsertSubvector(result, vector, element, (.)index.ZExtValue);
		return true;
	}

	/// llvm.vector.extract
	bool TranslateExtractVector(CallBase call, MachineIRBuilder builder)
	{
		let whole = call.GetOperand(0);
		let index = (ConstantInt)call.GetOperand(1);
		if (whole.mType.IsScalableVector)
			return false;
		let result = GetRegister(call);
		let vector = GetRegister(whole);
		if (IsSingle(call.mType))
		{
			if (IsSingle(whole.mType))
				return TranslateCopy(call, whole, builder);
			builder.BuildExtractVectorElement(result, vector, GetVectorIndex(index, builder));
			return true;
		}
		builder.BuildExtractSubvector(result, vector, (.)index.ZExtValue);
		return true;
	}

	bool TranslateShuffleVector(User user, MachineIRBuilder builder)
	{
		let first = user.GetOperand(0);
		// A ShuffleVector that operates on scalable vectors is a splat vector where the value of the splat vector is
		// the 0th element of the first operand.
		if (first.mType.IsScalableVector)
		{
			let value = GetRegister(first);
			let element = builder.BuildExtractVectorElementConstant(mRegInfo.GetType(value).Element, value, 0);
			builder.BuildSplatVector(GetRegister(user), element);
			return true;
		}
		let mask = (user is ShuffleVectorInst) ? ((ShuffleVectorInst)user).mMask : ((ConstantExpr)user).mMask;
		// As GISel does not represent <1 x > vectors as a separate type from scalars, we transform shuffle_vector with a
		// scalar output to an ExtractVectorElement. If the input type is also scalar it becomes a Copy.
		let count = (int)first.mType.NumElements;
		if (user.mType.NumElements == 1)
		{
			let element = mask[0];
			if (count == 1)
			{
				if ((element == 0) || (element == 1))
					return TranslateCopy(user, user.GetOperand(element), builder);
				builder.BuildUndef(GetRegister(user));
				return true;
			}
			let result = GetRegister(user);
			// Upstream compares numbers without a sign, for which poison is very large.
			if ((element >= 0) && (element < count))
				builder.BuildExtractVectorElementConstant(result, GetRegister(first), element);
			else if ((element >= 0) && (element < count * 2))
				builder.BuildExtractVectorElementConstant(result, GetRegister(user.GetOperand(1)), element - count);
			else
				builder.BuildUndef(result);
			return true;
		}
		// A single element src is transformed to a build_vector.
		if (count == 1)
		{
			let parts = scope List<Register>();
			Register undef = .None;
			for (let element in mask)
			{
				if ((element == 0) || (element == 1))
				{
					parts.Add(GetRegister(user.GetOperand(element)));
					continue;
				}
				if (!undef.IsValid)
				{
					undef = mRegInfo.CreateGeneric(TypeOf(first.mType));
					builder.BuildUndef(undef);
				}
				parts.Add(undef);
			}
			builder.BuildBuildVector(GetRegister(user), parts);
			return true;
		}
		let left = GetRegister(first);
		let right = GetRegister(user.GetOperand(1));
		builder.BuildShuffleVector(GetRegister(user), left, right, mask);
		return true;
	}

	// Memory

	bool TranslateAlloca(AllocaInst alloca)
	{
		if (alloca.mSwiftError)
			return true;
		if (alloca.IsStatic)
		{
			let result = GetRegister(alloca);
			mBuilder.BuildFrameIndex(result, GetFrameIndex(alloca));
			return true;
		}
		// Now we're in the harder dynamic case.
		var count = GetRegister(alloca.GetOperand(0));
		let sizeIRType = alloca.Context.GetInt(mLayout.PointerBits(alloca.mType.AddressSpace));
		let sizeType = TypeOf(sizeIRType);
		if (mRegInfo.GetType(count) != sizeType)
		{
			let wide = mRegInfo.CreateGeneric(sizeType);
			mBuilder.BuildZExtOrTrunc(wide, count);
			count = wide;
		}
		let type = alloca.mAllocatedType;
		let size = mRegInfo.CreateGeneric(sizeType);
		mBuilder.BuildMul(size, count, GetRegister(alloca.Context.GetInt(sizeIRType, mLayout.AllocSize(type))));
		// Round the size of the allocation up to the stack alignment size by add SA-1 to the size. This doesn't overflow because we're
		// computing an address inside an alloca.
		let stackAlign = mMF.mFrameLowering.mStackAlign;
		let lowBits = mBuilder.BuildConstant(sizeType, (int64)(stackAlign - 1));
		let sum = mBuilder.BuildAdd(sizeType, size, lowBits, .NoUWrap);
		let mask = mBuilder.BuildConstant(sizeType, ~(int64)(stackAlign - 1));
		let aligned = mBuilder.BuildAnd(sizeType, sum, mask);
		var alignment = Math.Max(alloca.mAlign, mLayout.PreferredAlign(type));
		if (alignment <= stackAlign)
			alignment = 1;
		mBuilder.BuildDynStackAlloc(GetRegister(alloca), aligned, alignment);
		mMF.mFrame.CreateVariableSizedObject(alignment, alloca);
		return true;
	}

	bool TranslateLoad(MemoryInst load)
	{
		let size = mLayout.StoreSize(load.mType);
		if (size == 0)
			return true;
		let registers = GetRegisters(load);
		let offsets = GetOffsets(load.mType);
		let pointer = load.Pointer;
		let base_ = GetRegister(pointer);
		let offsetType = TypeOf(mLayout.GetAddressType(pointer.mType));
		let aaInfo = AAMDNodes(load);
		var flags = mTLI.GetLoadMemOperandFlags(load, mLayout, mAnalyses.mAssumptions, mAnalyses.mLibrary);
		if ((mAnalyses.mAliases != null) && !flags.HasFlag(.Invariant) &&
			mAnalyses.mAliases.PointsToConstantMemory(MemoryLocation(pointer, .Precise(mLayout, load.mType), aaInfo)))
			flags |= .Invariant;
		let ranges = (registers.Count == 1) ? load.GetMetadata((.)MDKind.Range) : null;
		for (int i < registers.Count)
		{
			Register address = default;
			mBuilder.MaterializeObjectPtrOffset(ref address, base_, offsetType, offsets[i]);
			let mmo = mMF.CreateMemOperand(.(pointer, (int64)offsets[i]), flags, mRegInfo.GetType(registers[i]), MathExtras.CommonAlignment(load.mAlign, offsets[i]),
				aaInfo, ranges, load.mSyncScope, load.mOrdering);
			mBuilder.BuildLoad(registers[i], address, mmo);
		}
		return true;
	}

	bool TranslateStore(MemoryInst store)
	{
		let value = store.GetOperand(0), pointer = store.Pointer;
		if (mLayout.StoreSize(value.mType) == 0)
			return true;
		let registers = GetRegisters(value);
		let offsets = GetOffsets(value.mType);
		let base_ = GetRegister(pointer);
		let offsetType = TypeOf(mLayout.GetAddressType(pointer.mType));
		let flags = mTLI.GetStoreMemOperandFlags(store);
		for (int i < registers.Count)
		{
			Register address = default;
			mBuilder.MaterializeObjectPtrOffset(ref address, base_, offsetType, offsets[i]);
			let mmo = mMF.CreateMemOperand(.(pointer, (int64)offsets[i]), flags, mRegInfo.GetType(registers[i]), MathExtras.CommonAlignment(store.mAlign, offsets[i]),
				AAMDNodes(store), null, store.mSyncScope, store.mOrdering);
			mBuilder.BuildStore(registers[i], address, mmo);
		}
		return true;
	}

	/// The number of upstream.
	static int SyncScopeID(String scope_)
	{
		if ((scope_ == null) || scope_.IsEmpty)
			return 1;
		if (scope_ == "singlethread")
			return 0;
		CodeGenError.Fatal(scope $"synchronization scope '{scope_}'");
	}

	MachineMemOperand MakeAtomicOperand(MemoryInst inst, Register value) => mMF.CreateMemOperand(.(inst.Pointer), mTLI.GetAtomicMemOperandFlags(inst),
		mRegInfo.GetType(value), inst.mAlign, AAMDNodes(inst), null, inst.mSyncScope, inst.mOrdering, inst.mFailureOrdering);

	bool TranslateCmpXchg(MemoryInst inst)
	{
		let results = GetRegisters(inst);
		let address = GetRegister(inst.GetOperand(0));
		let expected = GetRegister(inst.GetOperand(1));
		let replacement = GetRegister(inst.GetOperand(2));
		mBuilder.BuildAtomicCmpXchgWithSuccess(results[0], results[1], address, expected, replacement, MakeAtomicOperand(inst, expected));
		return true;
	}

	bool TranslateAtomicRMW(MemoryInst inst)
	{
		if (ContainsBF16(inst))
			return false;
		let result = GetRegister(inst);
		let address = GetRegister(inst.GetOperand(0));
		let value = GetRegister(inst.GetOperand(1));
		int32 opcode;
		switch (inst.mOperation)
		{
		case .Xchg: opcode = TargetOpcode.G_ATOMICRMW_XCHG;
		case .Add: opcode = TargetOpcode.G_ATOMICRMW_ADD;
		case .Sub: opcode = TargetOpcode.G_ATOMICRMW_SUB;
		case .And: opcode = TargetOpcode.G_ATOMICRMW_AND;
		case .Nand: opcode = TargetOpcode.G_ATOMICRMW_NAND;
		case .Or: opcode = TargetOpcode.G_ATOMICRMW_OR;
		case .Xor: opcode = TargetOpcode.G_ATOMICRMW_XOR;
		case .Max: opcode = TargetOpcode.G_ATOMICRMW_MAX;
		case .Min: opcode = TargetOpcode.G_ATOMICRMW_MIN;
		case .UMax: opcode = TargetOpcode.G_ATOMICRMW_UMAX;
		case .UMin: opcode = TargetOpcode.G_ATOMICRMW_UMIN;
		case .FAdd: opcode = TargetOpcode.G_ATOMICRMW_FADD;
		case .FSub: opcode = TargetOpcode.G_ATOMICRMW_FSUB;
		case .FMax: opcode = TargetOpcode.G_ATOMICRMW_FMAX;
		case .FMin: opcode = TargetOpcode.G_ATOMICRMW_FMIN;
		case .FMaximum: opcode = TargetOpcode.G_ATOMICRMW_FMAXIMUM;
		case .FMinimum: opcode = TargetOpcode.G_ATOMICRMW_FMINIMUM;
		case .UIncWrap: opcode = TargetOpcode.G_ATOMICRMW_UINC_WRAP;
		case .UDecWrap: opcode = TargetOpcode.G_ATOMICRMW_UDEC_WRAP;
		case .USubCond: opcode = TargetOpcode.G_ATOMICRMW_USUB_COND;
		case .USubSat: opcode = TargetOpcode.G_ATOMICRMW_USUB_SAT;
		}
		mBuilder.BuildAtomicRMW(opcode, result, address, value, MakeAtomicOperand(inst, value));
		return true;
	}

	// Values for PHI nodes

	void FinishPendingPHIs()
	{
		let seen = scope HashSet<MachineBasicBlock>();
		for (let pending in mPendingPHIs)
		{
			let phi = pending.mSource;
			if (pending.mParts.IsEmpty)
				continue;
			let block = pending.mParts[0].mParent;
			mEntryBuilder.mDebugLoc = phi.DebugLoc;
			seen.Clear();
			void Add(MachineBasicBlock predecessor, List<Register> registers)
			{
				if (!block.IsPredecessor(predecessor) || !seen.Add(predecessor))
					return;
				for (int i < registers.Count)
					pending.mParts[i].Use(registers[i]).Block(predecessor);
			}
			for (int i < phi.NumIncoming)
			{
				let source = phi.GetIncomingBlock(i);
				let registers = GetRegisters(phi.GetIncomingValue(i));
				if (!mMachinePredecessors.TryGetValue(BlockEdge(source, phi.mParent), let predecessors))
				{
					Add(GetBlock(source), registers);
					continue;
				}
				for (let predecessor in predecessors)
					Add(predecessor, registers);
			}
		}
	}

	// Debug information

	void TranslateDebugRecords(Instruction inst)
	{
		if (inst.mDbgRecords == null)
			return;
		for (let record in inst.mDbgRecords)
		{
			if (record.IsLabel)
			{
				mBuilder.mDebugLoc = record.DebugLoc;
				mBuilder.BuildDbgLabel((MDNode)record.mArgs[0]);
				continue;
			}
			if (record.IsDeclare)
				TranslateDeclare(record);
			else
				TranslateDebugValue(record);
		}
	}

	MachineInstr BuildDebugValue(MachineOperand value, bool isIndirect, DbgRecord record, MDNode expression)
	{
		let result = mBuilder.BuildInstr(TargetOpcode.DBG_VALUE).Add(value);
		if (isIndirect)
			result.Imm(0);
		else
			result.Reg(.None, .Debug);
		return result.Add(.Metadata(record.Variable)).Add(.Metadata(expression));
	}

	void TranslateDebugValue(DbgRecord record)
	{
		// Act as if we're handling a debug intrinsic.
		mBuilder.mDebugLoc = record.DebugLoc;
		let value = record.LocationValue;
		if ((value == null) || (record.Location is DIArgList))
		{
			// DI cannot produce a valid DBG_VALUE, so produce an undef DBG_VALUE to terminate any prior location.
			BuildDebugValue(.Use(.None, .Debug), true, record, record.Expression);
			return;
		}
		if (let constant = value as Constant)
		{
			let expression = constant as ConstantExpr;
			let number = ((expression != null) && (expression.mOpcode == .IntToPtr)) ? (Constant)expression.GetOperand(0) : constant;
			// Insert $noreg if we didn't find a usable constant and had to drop it.
			MachineOperand operand = .Use(.None, .Debug);
			if (let integer = number as ConstantInt)
				operand = (integer.mValue.Width > 64) ? .CImm(integer) : .Imm((integer.mValue.Width == 1) ? (int64)integer.ZExtValue : integer.SExtValue);
			else if (let float = number as ConstantFP)
				operand = .FPImm(float);
			else if (number is ConstantPointerNull)
				operand = .Imm(0);
			BuildDebugValue(operand, true, record, record.Expression);
			return;
		}
		let alloca = value as AllocaInst;
		if ((alloca != null) && alloca.IsStatic && DIExpr.StartsWithDeref(record.Expression))
		{
			// If the value is an alloca and the expression starts with a dereference, track a stack slot instead of a register, as registers
			// may be clobbered.
			let elements = scope List<uint64>();
			DIExpr.GetElements(record.Expression, elements);
			elements.PopFront();
			mBuilder.BuildFIDbgValue(GetFrameIndex(alloca), record.Variable, DIExpr.Get(mSource.Context, elements));
			return;
		}
		if (TranslateEntryValue(false, value, record))
			return;
		for (let register in GetRegisters(value))
		{
			// FIXME: This does not handle register-indirect values at offset 0.
			BuildDebugValue(.Use(register, .Debug), false, record, record.Expression);
		}
	}

	void TranslateDeclare(DbgRecord record)
	{
		let address = record.LocationValue;
		if ((address == null) || (record.Location is DIArgList) || (address is UndefValue))
			return;
		let alloca = address as AllocaInst;
		if ((alloca != null) && alloca.IsStatic)
		{
			// Static allocas are tracked at the MF level, no need for DBG_VALUE instructions (in fact, they get ignored if they *do* exist).
			mMF.mVariables.Add(.() { mVariable = record.Variable, mExpression = record.Expression, mLocation = record.DebugLoc, mIsInStackSlot = true,
				mSlot = (.)GetFrameIndex(alloca) });
			return;
		}
		if (TranslateEntryValue(true, address, record))
			return;
		// A dbg.declare describes the address of a source variable, so lower it into an indirect DBG_VALUE.
		mBuilder.mDebugLoc = record.DebugLoc;
		BuildDebugValue(.Use(GetRegister(address), .Debug), true, record, record.Expression);
	}

	/// The value of an argument at the start of the function.
	bool TranslateEntryValue(bool isDeclare, Value value, DbgRecord record)
	{
		let argument = value as Argument;
		if (argument == null)
			return false;
		let elements = scope List<uint64>();
		DIExpr.GetElements(record.Expression, elements);
		// DW_OP_LLVM_entry_value
		if (elements.IsEmpty || (elements[0] != 0x1003))
			return false;
		// Arguments are lowered as a copy of a livein physical register.
		let registers = GetRegisters(argument);
		let def = (registers.Count == 1) ? mRegInfo.GetVirtualDef(registers[0]) : null;
		if ((def == null) || !def.IsCopy)
			return true;
		let physical = def[1].Reg.Physical;
		if (isDeclare)
		{
			// Append an op deref to account for the fact that this is a dbg_declare.
			elements.Add(DIExpr.cDeref);
			mMF.mVariables.Add(.() { mVariable = record.Variable, mExpression = DIExpr.Get(mSource.Context, elements), mLocation = record.DebugLoc, mRegister = physical });
		}
		else
			BuildDebugValue(.Use(.(physical), .Debug), false, record, record.Expression);
		return true;
	}
}
