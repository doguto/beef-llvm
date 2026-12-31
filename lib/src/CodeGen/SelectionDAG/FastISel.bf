// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/FastISel.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.BinaryFormat;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Selects instructions quickly, without optimizing: from the last one of a block to the first one, each on its own and without a graph.
/// What it does not know is left for SelectionDAGISel, so that every method here returns false or no register if it gives up.
///
/// Constants and addresses go to the start of the block, the area of local values. The instructions that need them come later in the block but were
/// selected before, so a value gets its register when its first user is selected.
abstract class FastISel
{
	/// A call that is about to be lowered.
	public class CallInfo
	{
		public IRType mRetType;
		public bool mRetSExt, mRetZExt, mIsVarArg, mIsInReg, mDoesNotReturn, mIsPatchPoint;
		public bool mIsReturnValueUsed = true;
		public bool mIsTailCall;
		public int mNumFixedArgs = -1;
		public uint32 mCallConv = CallingConv.cC;
		public Value mCallee;
		public MCSymbol mSymbol;
		public List<ArgListEntry> mArgs = new .() ~ delete _;
		/// Null for a call that is not in IR.
		public CallBase mCall;
		/// What the target found out.
		public MachineInstr mInst;
		public Register mResultReg;
		public int mNumResultRegs;
		public List<Value> mOutValues = new .() ~ delete _;
		public List<ArgFlags> mOutFlags = new .() ~ delete _;
		public List<Register> mOutRegs = new .() ~ delete _;
		public List<InputArg> mIns = new .() ~ delete _;
		public List<Register> mInRegs = new .() ~ delete _;

		public void SetCallee(IRType resultType, IRType functionType, Value callee, MCSymbol symbol, CallBase call, int numFixedArgs)
		{
			mRetType = resultType;
			mCallee = callee;
			mSymbol = symbol;
			mIsInReg = call.GetRetAttr(.InReg) != null;
			mDoesNotReturn = call.DoesNotReturn;
			mIsVarArg = functionType.mVarArg;
			mIsReturnValueUsed = call.HasUses;
			mRetSExt = call.GetRetAttr(.SExt) != null;
			mRetZExt = call.GetRetAttr(.ZExt) != null;
			mCallConv = call.mCallingConv;
			mNumFixedArgs = numFixedArgs;
			mCall = call;
		}
	}

	/// Registers of values that only this block uses.
	protected Dictionary<Value, Register> mLocalValueMap = new .() ~ delete _;
	protected readonly FunctionLoweringInfo mFuncInfo;
	protected readonly MachineFunction mMF;
	protected readonly MachineRegisterInfo mMRI;
	protected readonly TargetMachine mTM;
	protected readonly DataLayout mDL;
	protected readonly TargetInstrInfo mTII;
	protected readonly TargetLowering mTLI;
	protected readonly TargetRegisterInfo mTRI;
	protected readonly TargetLibraryInfo mLibInfo;
	/// What new instructions get from the one that is being selected.
	protected MDNode mDebugLoc, mPCSections;
	/// The last instruction of the area of local values, or null if there is none.
	MachineInstr mLastLocalValue;
	/// The last instruction that was in the block before anything was selected here, or null.
	MachineInstr mEmitStart;
	/// Where the code for the instruction that is being selected begins.
	MachineInstr mSavedInsertPoint;

	public this(FunctionLoweringInfo funcInfo, TargetLibraryInfo libInfo)
	{
		mFuncInfo = funcInfo;
		mLibInfo = libInfo;
		mMF = funcInfo.mMF;
		mMRI = mMF.mRegInfo;
		mTLI = funcInfo.mTLI;
		mTM = mMF.TargetMachine;
		mDL = mMF.DataLayout;
		mTII = mMF.mInstrInfo;
		mTRI = mMF.mRegisterInfo;
	}

	protected Context Context => mMF.mSource.mModule.mContext;

	public MachineInstr LastLocalValue
	{
		get => mLastLocalValue;
		set
		{
			mEmitStart = value;
			mLastLocalValue = value;
		}
	}

	// What the target does

	/// Selects an instruction that is not the same for all targets, or for which the way of all targets did not work.
	protected abstract bool FastSelectInstruction(Instruction inst);
	/// Changes an operand of an instruction to the memory that a load reads.
	protected virtual bool TryToFoldLoadIntoMI(MachineInstr inst, int operand, MemoryInst load) => false;
	protected virtual bool FastLowerArguments() => false;
	protected virtual bool FastLowerCall(CallInfo info) => false;
	protected virtual bool FastLowerIntrinsicCall(CallBase call) => false;
	/// Instructions for a node with the opcode of ISD, whose operands are registers (r) or immediates (i).
	protected virtual Register FastEmit(MVT type, MVT resultType, int32 opcode) => .None;
	protected virtual Register FastEmitR(MVT type, MVT resultType, int32 opcode, Register op0) => .None;
	protected virtual Register FastEmitRR(MVT type, MVT resultType, int32 opcode, Register op0, Register op1) => .None;
	protected virtual Register FastEmitRI(MVT type, MVT resultType, int32 opcode, Register op0, uint64 imm) => .None;
	protected virtual Register FastEmitI(MVT type, MVT resultType, int32 opcode, uint64 imm) => .None;
	protected virtual Register FastEmitF(MVT type, MVT resultType, int32 opcode, ConstantFP value) => .None;
	protected virtual Register FastMaterializeConstant(Constant constant) => .None;
	protected virtual Register FastMaterializeAlloca(AllocaInst alloca) => .None;
	/// For the positive zero.
	protected virtual Register FastMaterializeFloatZero(ConstantFP value) => .None;

	// Blocks and the area of local values

	/// Sets the block that instructions go to from now on.
	public void StartNewBlock()
	{
		Runtime.Assert(mLocalValueMap.IsEmpty, "local values of another block are left");
		// Labels and copies that are there already come before all local values.
		LastLocalValue = mFuncInfo.mBlock.mLast;
	}

	public void FinishBasicBlock() => FlushLocalValueMap();

	/// Lowers the arguments of the function if that is easy.
	public bool LowerArguments()
	{
		if (!mFuncInfo.mCanLowerReturn || !FastLowerArguments())
			return false;
		// Other blocks may use them.
		for (let arg in mMF.mSource.mArgs)
			mFuncInfo.mValueMap[arg] = mLocalValueMap[arg];
		return true;
	}

	/// The register that an instruction defines if it is the only virtual one that it has.
	static Register FindLocalRegDef(MachineInstr inst)
	{
		Register def = default;
		for (let operand in ref inst.mOperands)
		{
			if (!operand.IsReg)
				continue;
			if (operand.IsDef)
			{
				if (def.IsValid)
					return .None;
				def = operand.Reg;
			}
			else if (operand.Reg.IsVirtual)
				return .None;
		}
		return def;
	}

	bool IsUsedByPhis(Register register)
	{
		for (let update in mFuncInfo.mPHINodesToUpdate)
		{
			if (update.register == register)
				return true;
		}
		return false;
	}

	/// Forgets the local values, so that the next instruction makes its own ones next to it.
	void FlushLocalValueMap()
	{
		if (mLastLocalValue != mEmitStart)
		{
			// An instruction that was given up may have left local values that nothing uses.
			let firstNonValue = mLastLocalValue.mNext;
			MachineInstr previous;
			for (var inst = mLastLocalValue; inst != mEmitStart; inst = previous)
			{
				previous = inst.mPrev;
				let register = FindLocalRegDef(inst);
				if (!register.IsValid || mFuncInfo.mRegsWithFixups.Contains(register) || IsUsedByPhis(register) || !mMRI.HasNoUsesNoDebug(register))
					continue;
				inst.Erase();
			}
			if (firstNonValue != null)
			{
				// The first one that is left needs a location if the line table should have one there.
				let first = (mEmitStart != null) ? mEmitStart.mNext : mFuncInfo.mBlock.mFirst;
				if ((first != firstNonValue) && (first.mDebugLoc == null))
					first.mDebugLoc = firstNonValue.mDebugLoc;
			}
		}
		mLocalValueMap.Clear();
		mLastLocalValue = mEmitStart;
		RecomputeInsertPoint();
		mSavedInsertPoint = mFuncInfo.mInsertPoint;
	}

	/// Puts the next instruction after the local values, which is before everything that was selected so far.
	public void RecomputeInsertPoint()
	{
		if (mLastLocalValue != null)
		{
			mFuncInfo.mBlock = mLastLocalValue.mParent;
			mFuncInfo.mInsertPoint = mLastLocalValue.mNext;
		}
		else
			mFuncInfo.mInsertPoint = mFuncInfo.mBlock.FirstNonPHI;
	}

	/// Removes the instructions from begin on that come before end, which is null at the end of the block.
	public void RemoveDeadCode(MachineInstr begin, MachineInstr end)
	{
		for (var inst = begin; inst != end;)
		{
			if (mSavedInsertPoint == inst)
				mSavedInsertPoint = end;
			if (mEmitStart == inst)
				mEmitStart = end;
			if (mLastLocalValue == inst)
				mLastLocalValue = end;
			let dead = inst;
			inst = inst.mNext;
			dead.Erase();
		}
		RecomputeInsertPoint();
	}

	/// Puts instructions into the area of local values from now on. Returns where they went before.
	protected MachineInstr EnterLocalValueArea()
	{
		let old = mFuncInfo.mInsertPoint;
		RecomputeInsertPoint();
		return old;
	}

	protected void LeaveLocalValueArea(MachineInstr old)
	{
		let last = (mFuncInfo.mInsertPoint != null) ? mFuncInfo.mInsertPoint.mPrev : mFuncInfo.mBlock.mLast;
		if (last != null)
			mLastLocalValue = last;
		mFuncInfo.mInsertPoint = old;
	}

	// Values

	/// The register for a value of a simple type, which gets one if it has none yet.
	protected Register GetRegForValue(Value value)
	{
		let realVT = mTLI.GetValueType(mDL, value.mType, true);
		if (!realVT.IsSimple)
			return .None;
		// Arguments have registers no matter whether this can handle their types, so look at the type first.
		var type = realVT.Simple;
		if (!mTLI.IsTypeLegal(type))
		{
			if ((type != MVT.i1) && (type != MVT.i8) && (type != MVT.i16))
				return .None;
			type = mTLI.GetTypeToTransformTo(type).Simple;
		}
		let known = LookUpRegForValue(value);
		if (known.IsValid)
			return known;
		// The instruction is selected later.
		if ((value is Instruction) && !IsStaticAlloca(value))
			return mFuncInfo.InitializeRegForValue(value);
		let saved = EnterLocalValueArea();
		let register = MaterializeRegForValue(value, type);
		LeaveLocalValueArea(saved);
		return register;
	}

	protected bool IsStaticAlloca(Value value) => (value is AllocaInst) && mFuncInfo.mStaticAllocaMap.ContainsKey((AllocaInst)value);

	Register MaterializeConstant(Value value, MVT type)
	{
		if (let number = value as ConstantInt)
			return (number.mValue.ActiveBits <= 64) ? FastEmitI(type, type, ISD.Constant, number.ZExtValue) : .None;
		if (let alloca = value as AllocaInst)
			return FastMaterializeAlloca(alloca);
		if (value is ConstantPointerNull)
			return GetRegForValue(Context.GetInt(mDL.GetIntPtrType(value.mType), 0));
		if (let number = value as ConstantFP)
		{
			var register = number.IsNullValue ? FastMaterializeFloatZero(number) : FastEmitF(type, type, ISD.ConstantFP, number);
			if (!register.IsValid)
			{
				// Try to emit the constant by using an integer constant with a cast.
				let intVT = mTLI.GetPointerTy(mDL);
				let integer = number.mValue.ConvertToInteger(intVT.Bits, false, .TowardZero, let isExact);
				if (isExact)
				{
					let source = GetRegForValue(Context.GetInt(Context.GetInt(intVT.Bits), integer));
					if (source.IsValid)
						register = FastEmitR(intVT, type, ISD.SINT_TO_FP, source);
				}
			}
			return register;
		}
		if ((value is ConstantExpr) || (value is Instruction))
		{
			let user = (User)value;
			if (!SelectOperator(user, OpcodeOf(user)) && (!(value is Instruction) || !FastSelectInstruction((Instruction)value)))
				return .None;
			return LookUpRegForValue(value);
		}
		if (value is UndefValue)
		{
			let register = CreateResultReg(mTLI.GetRegClassFor(type));
			Build(TargetOpcode.IMPLICIT_DEF).Def(register);
			return register;
		}
		return .None;
	}

	protected static Opcode OpcodeOf(User user) => (user is ConstantExpr) ? ((ConstantExpr)user).mOpcode : ((Instruction)user).mOpcode;

	/// Makes a value that no instruction makes.
	Register MaterializeRegForValue(Value value, MVT type)
	{
		Register register = default;
		if (let constant = value as Constant)
			register = FastMaterializeConstant(constant);
		if (!register.IsValid)
			register = MaterializeConstant(value, type);
		// It stays in the area of local values, so only this block can use it.
		if (register.IsValid)
		{
			mLocalValueMap[value] = register;
			mLastLocalValue = mMRI.GetVirtualDef(register);
		}
		return register;
	}

	protected Register LookUpRegForValue(Value value)
	{
		// Values that other blocks use, and all instructions, are in the map of the function.
		if (mFuncInfo.mValueMap.TryGetValue(value, let register))
			return register;
		return mLocalValueMap.TryGetValue(value, let local) ? local : .None;
	}

	/// Remembers where the result of an instruction is. If its users have another register already, that one is replaced at the end of the function.
	protected void UpdateValueMap(Value value, Register register, int count = 1)
	{
		if (!(value is Instruction))
		{
			mLocalValueMap[value] = register;
			return;
		}
		if (mFuncInfo.mValueMap.TryGetValue(value, let assigned) && assigned.IsValid)
		{
			if (assigned == register)
				return;
			for (int i < count)
			{
				mFuncInfo.mRegFixups[.(assigned.mID + (uint32)i)] = .(register.mID + (uint32)i);
				mFuncInfo.mRegsWithFixups.Add(.(register.mID + (uint32)i));
			}
		}
		mFuncInfo.mValueMap[value] = register;
	}

	/// The index of a GEP as wide as a pointer.
	protected Register GetRegForGEPIndex(MVT pointerVT, Value index)
	{
		let register = GetRegForValue(index);
		if (!register.IsValid)
			return .None;
		let indexVT = mTLI.GetValueType(mDL, index.mType);
		if (indexVT.Bits < pointerVT.Bits)
			return FastEmitR(indexVT.Simple, pointerVT, ISD.SIGN_EXTEND, register);
		if (indexVT.Bits > pointerVT.Bits)
			return FastEmitR(indexVT.Simple, pointerVT, ISD.TRUNCATE, register);
		return register;
	}

	// Making instructions

	protected MachineInstr Build(int opcode) => Build(opcode, mDebugLoc);

	protected MachineInstr Build(int opcode, MDNode debugLoc)
	{
		let inst = mMF.Build(mFuncInfo.mBlock, mFuncInfo.mInsertPoint, opcode, debugLoc);
		if (mPCSections != null)
			inst.PCSections = mPCSections;
		return inst;
	}

	protected Register CreateResultReg(TargetRegisterClass regClass) => mMF.CreateVirtual(regClass);

	/// The register, or a copy of it if its class cannot become the one of the operand.
	protected Register ConstrainOperandRegClass(MCInstrDesc desc, Register register, int operand)
	{
		if (!register.IsVirtual)
			return register;
		let regClass = mTII.GetRegClass(desc, operand);
		if (mMRI.ConstrainClass(register, regClass) != null)
			return register;
		let copy = CreateResultReg(regClass);
		Build(TargetOpcode.COPY).Def(copy).Use(register);
		return copy;
	}

	/// Builds an instruction with registers and then immediates as operands. A result in a fixed register gets copied.
	protected Register FastEmitInst(int opcode, TargetRegisterClass regClass, Span<Register> registers, Span<uint64> immediates = default)
	{
		let desc = mTII.Get(opcode);
		let result = CreateResultReg(regClass);
		let count = (int)desc.mNumDefs;
		let operands = scope Register[registers.Length];
		for (int i < registers.Length)
			operands[i] = ConstrainOperandRegClass(desc, registers[i], count + i);
		let inst = Build(opcode);
		if (count >= 1)
			inst.Def(result);
		for (let register in operands)
			inst.Use(register);
		for (let imm in immediates)
			inst.Imm((int64)imm);
		if (count == 0)
			Build(TargetOpcode.COPY).Def(result).Use(desc.mImplicitDefs[0]);
		return result;
	}

	protected Register FastEmitInst(int opcode, TargetRegisterClass regClass) => FastEmitInst(opcode, regClass, default(Span<Register>));

	/// Copies a part of a register.
	protected Register FastEmitExtractSubReg(MVT resultType, Register register, int subReg)
	{
		let result = CreateResultReg(mTLI.GetRegClassFor(resultType));
		mMRI.ConstrainClass(register, mTRI.GetSubClassWithSubReg(mMRI.GetClass(register), subReg));
		Build(TargetOpcode.COPY).Def(result).Use(register, subReg);
		return result;
	}

	/// Clears all bits but the lowest one.
	protected Register FastEmitZExtFromI1(MVT type, Register register) => FastEmitRI(type, type, ISD.AND, register, 1);

	/// The same as FastEmitRI, but the immediate goes to a register if no instruction takes it.
	protected Register FastEmitRIOrRR(MVT type, int32 firstOpcode, Register register, uint64 value, MVT immediateType)
	{
		var opcode = firstOpcode;
		var imm = value;
		if (((opcode == ISD.MUL) || (opcode == ISD.UDIV)) && MathExtras.IsPowerOf2(imm))
		{
			opcode = (opcode == ISD.MUL) ? ISD.SHL : ISD.SRL;
			imm = (.)MathExtras.Log2(imm);
		}
		// Horrible hack (to be removed), check to make sure shift amounts are in-range.
		if (((opcode == ISD.SHL) || (opcode == ISD.SRA) || (opcode == ISD.SRL)) && (imm >= (uint64)type.Bits))
			return .None;
		let direct = FastEmitRI(type, type, opcode, register, imm);
		if (direct.IsValid)
			return direct;
		var material = FastEmitI(immediateType, immediateType, ISD.Constant, imm);
		if (!material.IsValid)
		{
			material = GetRegForValue(Context.GetInt(Context.GetInt(type.Bits), imm));
			if (!material.IsValid)
				return .None;
		}
		return FastEmitRR(type, type, opcode, register, material);
	}

	// Branches

	protected void AddSuccessor(BasicBlock source, MachineBasicBlock target)
	{
		if (mFuncInfo.mBPI != null)
			mFuncInfo.mBlock.AddSuccessor(target, mFuncInfo.mBPI.GetEdgeProbability(source, target.mSource));
		else
			mFuncInfo.mBlock.AddSuccessorWithoutProbability(target);
	}

	/// Goes to a block, for which nothing is needed if it is the next one.
	protected void FastEmitBranch(MachineBasicBlock target, MDNode debugLoc)
	{
		let block = mFuncInfo.mBlock.mSource;
		// A block with only a branch keeps it for its line number.
		if ((block.mFirst == block.mLast) || !mFuncInfo.mBlock.IsLayoutSuccessor(target))
			mTII.InsertBranch(mFuncInfo.mBlock, target, null, default, debugLoc);
		AddSuccessor(block, target);
	}

	/// Goes to the block for false after the conditional branch to the one for true.
	protected void FinishCondBranch(BasicBlock source, MachineBasicBlock ifTrue, MachineBasicBlock ifFalse)
	{
		// The same block cannot be a successor twice.
		if (ifTrue != ifFalse)
			AddSuccessor(source, ifTrue);
		FastEmitBranch(ifFalse, mDebugLoc);
	}

	/// Makes the operands of the PHI nodes in the successors. Whatever a node needs goes to the end of the block, before its branch.
	bool HandlePhisInSuccessorBlocks(BasicBlock block)
	{
		let updates = mFuncInfo.mPHINodesToUpdate;
		mFuncInfo.mOrigNumPHINodesToUpdate = updates.Count;
		let successors = scope List<BasicBlock>();
		block.GetSuccessors(successors);
		let handled = scope HashSet<MachineBasicBlock>();
		for (let successor in successors)
		{
			if (!(successor.mFirst is PHINode))
				continue;
			let target = mFuncInfo.GetBlock(successor);
			if (!handled.Add(target))
				continue;
			var place = target.mFirst;
			for (let phi in successor.Phis)
			{
				if (!phi.HasUses)
					continue;
				// Only types that take one register can be handled, so that there is one machine PHI node for each.
				let type = mTLI.GetValueType(mDL, phi.mType, true);
				var register = Register.None;
				if (((type != MVT.Other) && mTLI.IsTypeLegal(type)) || (type == MVT.i1) || (type == MVT.i8) || (type == MVT.i16))
				{
					let value = phi.GetValueFor(block);
					SetLocation(value as Instruction);
					register = GetRegForValue(value);
				}
				if (!register.IsValid)
				{
					updates.Resize(mFuncInfo.mOrigNumPHINodesToUpdate);
					return false;
				}
				updates.Add((place, register));
				place = place.mNext;
				SetLocation(null);
			}
		}
		return true;
	}

	void SetLocation(Instruction inst)
	{
		mDebugLoc = inst?.DebugLoc;
		mPCSections = inst?.GetMetadata((.)MDKind.PCSections);
	}

	// Loads and stores

	/// Tries to make a load, which is the last thing before inst that has code, an operand of the machine instruction that uses it.
	public bool TryToFoldLoad(MemoryInst load, Instruction inst)
	{
		// The instructions between them have become a part of inst, so follow the only users.
		int maxUsers = 6;
		var user = (Instruction)load.SingleUse.mUser;
		while ((user != inst) && (user.mParent == inst.mParent) && (--maxUsers != 0))
		{
			if (!user.HasOneUse)
				return false;
			user = (Instruction)user.SingleUse.mUser;
		}
		if ((user != inst) || load.IsVolatile)
			return false;
		// The register has to exist already, because inst uses it. It may be used several times, for example by a select, and only one of the operands
		// can be memory. With a fixup, there are other users.
		let register = GetRegForValue(load);
		if (!register.IsValid || !mMRI.HasOneUse(register) || mFuncInfo.mRegsWithFixups.Contains(register))
			return false;
		for (let machineUser in mMRI.Instructions(register))
		{
			for (int i < machineUser.NumOperands)
			{
				if (!machineUser[i].IsReg || (machineUser[i].Reg != register))
					continue;
				mFuncInfo.mInsertPoint = machineUser;
				mFuncInfo.mBlock = machineUser.mParent;
				return TryToFoldLoadIntoMI(machineUser, i, load);
			}
		}
		return false;
	}

	/// Whether an index of a GEP is an addition of a constant that can be a part of the offset.
	protected bool CanFoldAddIntoGEP(User gep, Value add)
	{
		if (!((add is ConstantExpr) || (add is Instruction)) || (OpcodeOf((User)add) != .Add))
			return false;
		// The type has to be as wide as the pointer, or a wrap would be lost.
		if (mDL.SizeInBits(gep.mType) != mDL.SizeInBits(add.mType))
			return false;
		// In another block, the operands may have no registers.
		if ((add is Instruction) && (mFuncInfo.GetBlock(((Instruction)add).mParent) != mFuncInfo.mBlock))
			return false;
		return ((User)add).GetOperand(1) is ConstantInt;
	}

	/// What a load or a store does.
	protected MachineMemOperand CreateMemOperandFor(MemoryInst inst)
	{
		let isLoad = inst.mOpcode == .Load;
		let type = isLoad ? inst.mType : ((Value)inst.GetOperand(0)).mType;
		var flags = isLoad ? MachineMemOperand.Flags.Load : MachineMemOperand.Flags.Store;
		if (inst.IsVolatile)
			flags |= .Volatile;
		if (inst.HasMetadataOf((.)MDKind.NonTemporal))
			flags |= .NonTemporal;
		if (inst.HasMetadataOf((.)MDKind.Dereferenceable))
			flags |= .Dereferenceable;
		if (inst.HasMetadataOf((.)MDKind.InvariantLoad))
			flags |= .Invariant;
		return mMF.CreateMemOperand(.(inst.Pointer), flags, .Scalar((.)mDL.StoreSize(type) * 8), inst.mAlign, .(inst), inst.GetMetadata((.)MDKind.Range));
	}

	/// The predicate of a comparison, which is FFalse or FTrue if the result does not depend on the operands because they are the same.
	protected CmpPredicate OptimizeCmpPredicate(CmpInst compare)
	{
		let predicate = compare.mPredicate;
		if (compare.GetOperand(0) != compare.GetOperand(1))
			return predicate;
		switch (predicate)
		{
		case .OEQ, .OGE, .OLE, .ORD: return .ORD;
		case .UGT, .ULT, .UNE, .UNO: return .UNO;
		case .FFalse, .OGT, .OLT, .ONE, .INE, .IUGT, .IULT, .ISGT, .ISLT: return .FFalse;
		case .FTrue, .UEQ, .UGE, .ULE, .IEQ, .IUGE, .IULE, .ISGE, .ISLE: return .FTrue;
		}
	}
}
