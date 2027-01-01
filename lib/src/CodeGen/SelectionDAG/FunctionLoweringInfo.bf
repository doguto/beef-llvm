// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/FunctionLoweringInfo.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// What holds for a whole function while its blocks are lowered one by one.
class FunctionLoweringInfo
{
	/// What is known about a virtual register that is live between blocks.
	public class LiveOutInfo
	{
		public int mNumSignBits;
		public bool mIsValid = true;
		public KnownBits mKnown = .(1);
	}

	public IRFunction mFunc;
	public MachineFunction mMF;
	public TargetLowering mTLI;
	/// Whether the result fits into registers. Otherwise mDemoteRegister holds the address to write it to.
	/// Null without optimization.
	public BranchProbabilityInfo mBPI;
	public bool mCanLowerReturn;
	public Register mDemoteRegister;
	/// Whether the function saves registers by copies to virtual ones.
	public bool mSplitCSR;
	Dictionary<BasicBlock, MachineBasicBlock> mBlockMap = new .() ~ delete _;
	/// The first register of each value that is used in more than one block.
	public Dictionary<Value, Register> mValueMap = new .() ~ delete _;
	Dictionary<Register, Value> mRegisterToValue = new .() ~ delete _;
	public Dictionary<AllocaInst, int> mStaticAllocaMap = new .() ~ delete _;
	Dictionary<Argument, int> mArgumentFrameIndices = new .() ~ delete _;
	/// How to extend a value for its uses in other blocks.
	Dictionary<Value, int32> mPreferredExtendType = new .() ~ delete _;
	public HashSet<BasicBlock> mVisitedBlocks = new .() ~ delete _;
	/// PHI nodes of successors that wait for the block they come from.
	public List<(MachineInstr phi, Register register)> mPHINodesToUpdate = new .() ~ delete _;
	public int mOrigNumPHINodesToUpdate;
	Dictionary<Register, LiveOutInfo> mLiveOutInfo = new .() ~ DeleteDictionaryAndValues!(_);
	/// Registers whose uses have to be replaced.
	public Dictionary<Register, Register> mRegFixups = new .() ~ delete _;
	/// Registers that take the place of others.
	public HashSet<Register> mRegsWithFixups = new .() ~ delete _;

	/// Debug values of arguments, for the start of the function.
	public List<MachineInstr> mArgDbgValues = new .() ~ delete _;
	/// Arguments that one of these describes.
	public BitVector mDescribedArgs = new .() ~ delete _;
	/// Declarations that the table of variables has.
	/// Where the variables are according to assignment tracking. Without that, this is null and the records tell.
	public FunctionVarLocs mVarLocs ~ delete _;
	public HashSet<DbgRecord> mPreprocessedDeclares = new .() ~ delete _;

	/// The block that is being lowered.
	public MachineBasicBlock mBlock;
	/// Where code goes in it, or null for the end.
	public MachineInstr mInsertPoint;
	public Register mExceptionPointer, mExceptionSelector;
	public int mCurrentCallSite;

	int32 GetPreferredExtendForValue(Instruction inst)
	{
		// Comparisons and arguments that need the sign are cheaper with it. Without one of these, the choice is free.
		int signedCount = 0, unsignedCount = 0;
		for (let use in inst.Uses)
		{
			if (let compare = use.mUser as CmpInst)
			{
				signedCount += compare.mPredicate.IsSigned ? 1 : 0;
				unsignedCount += compare.mPredicate.IsUnsigned ? 1 : 0;
			}
			if (let call = use.mUser as CallBase)
			{
				let index = use.OperandIndex;
				if (index >= call.mNumArgs)
					continue;
				unsignedCount += call.ParamHasAttr(index, .ZExt) ? 1 : 0;
				signedCount += call.ParamHasAttr(index, .SExt) ? 1 : 0;
			}
		}
		return (signedCount > unsignedCount) ? ISD.SIGN_EXTEND : ISD.ANY_EXTEND;
	}

	/// Whether a value needs a register because other blocks or PHI nodes use it.
	static bool IsUsedOutsideOfDefiningBlock(Instruction inst)
	{
		if (!inst.HasUses)
			return false;
		if (inst is PHINode)
			return true;
		for (let use in inst.Uses)
		{
			let user = use.mUser as Instruction;
			if ((user != null) && ((user.mParent != inst.mParent) || (user is PHINode)))
				return true;
		}
		return false;
	}

	/// Makes blocks, registers and stack slots for a function.
	public void Set(MachineFunction func, SelectionDAG dag)
	{
		mMF = func;
		mFunc = func.mSource;
		mTLI = dag.mTLI;
		let layout = func.DataLayout;
		let returnOuts = scope List<OutputArg>();
		mTLI.GetReturnInfo(mFunc, returnOuts);
		mCanLowerReturn = mTLI.CanLowerReturn(mFunc.mCallingConv, func, mFunc.FunctionType.mVarArg, returnOuts, mFunc.ReturnType);
		// If this personality uses funclets, we need to do a bit more work.
		let personality = EHPersonality.Classify(mFunc.Personality);
		let ehInfo = personality.IsFunclet ? func.mWinEHInfo : null;
		if (ehInfo != null)
		{
			// Calculate state numbers if we haven't already.
			if (personality == .MSVC_CXX)
				ehInfo.CalculateCXX(mFunc);
			else if (personality.IsAsynchronous)
				ehInfo.CalculateSEH(mFunc);
			else
				ehInfo.CalculateClr(mFunc);
		}
		let stackAlign = func.mFrameLowering.mStackAlign;

		for (let block in mFunc.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (let alloca = inst as AllocaInst)
				{
					let type = alloca.mAllocatedType;
					let alignment = alloca.mAlign;
					if (alloca.IsStatic && (func.mFrameLowering.mIsStackRealignable || (alignment <= stackAlign)))
					{
						var size = layout.AllocSize(type) * ((ConstantInt)alloca.GetOperand(0)).ZExtValue;
						if (size == 0)
							size = 1;
						// The tables have the offsets of the catch handlers' objects, which Win64 wants next to the arguments.
						let isCatchObject = (ehInfo != null) && ehInfo.IsCatchObject(alloca);
						int frameIndex;
						if (isCatchObject && mTLI.NeedsFixedCatchObjects)
						{
							frameIndex = func.mFrame.CreateFixedObject((.)size, 0, false, true);
							func.mFrame.SetObjectAlign(frameIndex, alignment);
						}
						else
							frameIndex = func.mFrame.CreateObject((.)size, alignment, false, alloca);
						mStaticAllocaMap[alloca] = frameIndex;
						// Update the catch handler information.
						if (isCatchObject)
							ehInfo.SetCatchFrameIndex(alloca, (.)frameIndex);
					}
					else
						func.mFrame.CreateVariableSizedObject((alignment <= stackAlign) ? 1 : alignment, alloca);
				}
				else if (let call = inst as CallBase)
				{
					if (call.Callee is InlineAsm)
						NoteInlineAsm(call, dag);
					if (call.IntrinsicID == .VaStart)
						func.mFrame.mHasVAStart = true;
					else if (call.IntrinsicID == .FakeUse)
						func.mHasFakeUses = true;
					if ((call.mTailKind == .MustTail) && mFunc.FunctionType.mVarArg)
						func.mFrame.mHasMustTailInVarArgFunc = true;
					if (call.HasFnAttr(.ReturnsTwice))
						func.mExposesReturnsTwice = true;
				}

				if (IsUsedOutsideOfDefiningBlock(inst) && (!(inst is AllocaInst) || !mStaticAllocaMap.ContainsKey((AllocaInst)inst)))
					InitializeRegForValue(inst);
				if (dag.mOptLevel != .None)
					mPreferredExtendType[inst] = GetPreferredExtendForValue(inst);
			}
		}

		let types = scope List<EVT>();
		for (let block in mFunc.Blocks)
		{
			let first = block.FirstNonPHI;
			// Don't create MachineBasicBlocks for imaginary EH pad blocks. These blocks are really data, and no instructions can live here.
			if (block.IsEHPad && !(first is LandingPadInst))
			{
				// If this is a non-landingpad EH pad, mark this function as using funclets.
				// FIXME: SEH catchpads do not create EH scope/funclets, so we could avoid setting this in such cases in order to improve frame layout.
				if (ehInfo == null)
					CodeGenError.Fatal(scope $"function '{mFunc.Name}' has an exception pad that its personality function does not use");
				func.mHasEHScopes = true;
				func.mHasEHFunclets = true;
				func.mFrame.mHasOpaqueSPAdjustment = true;
				if (first is CatchSwitchInst)
					continue;
			}
			let machineBlock = func.AddBlock(block);
			machineBlock.mIsEHPad = block.IsEHPad;
			mBlockMap[block] = machineBlock;
			for (let use in block.Uses)
			{
				if ((use.mUser is BlockAddress) && use.mUser.HasUses)
					machineBlock.mAddressTakenSource = block;
			}
			for (let phi in block.Phis)
			{
				if (!phi.HasUses || phi.mType.IsEmptyType)
					continue;
				var register = mValueMap[phi];
				types.Clear();
				CodeGenAnalysis.ComputeValueVTs(mTLI, layout, phi.mType, types);
				for (let type in types)
				{
					for (int i < mTLI.GetNumRegisters(type))
					{
						func.Build(machineBlock, null, TargetOpcode.PHI, phi.DebugLoc).Def(register);
						register.mID++;
					}
				}
			}
		}
		// Map all BB references in the WinEH data to MBBs.
		if (ehInfo != null)
			ehInfo.MapBlocks(mBlockMap);
	}

	Dictionary<Value, Register> mCatchPadPointers = new .() ~ delete _;

	/// The register that gets the exception at the start of a catchpad.
	public Register GetCatchPadExceptionPointer(Value pad, TargetRegisterClass regClass)
	{
		if (!mCatchPadPointers.TryGetValue(pad, var register))
		{
			register = mMF.CreateVirtual(regClass);
			mCatchPadPointers[pad] = register;
		}
		return register;
	}

	/// Overwriting the stack pointer changes how the frame can be addressed.
	void NoteInlineAsm(CallBase call, SelectionDAG dag)
	{
		for (let register in mTLI.GetInlineAsmClobbers(call, .. scope List<MCRegister>()))
		{
			if (register == mTLI.mStackPointerRegister.Physical)
				mMF.mFrame.mHasOpaqueSPAdjustment = true;
		}
	}

	public MachineBasicBlock GetBlock(BasicBlock block) => mBlockMap[block];
	/// For users that make the blocks themselves.
	public void SetBlock(BasicBlock block, MachineBasicBlock machineBlock) => mBlockMap[block] = machineBlock;
	public bool IsExported(Value value) => mValueMap.ContainsKey(value);
	/// ISD.ANY_EXTEND if there is no preference.
	public int32 GetPreferredExtendType(Value value) => mPreferredExtendType.TryGetValue(value, let kind) ? kind : ISD.ANY_EXTEND;

	// Registers

	public Register CreateReg(MVT type) => mMF.CreateVirtual(mTLI.GetRegClassFor(type));

	/// Makes registers with consecutive numbers for all parts of a type and returns the first one.
	public Register CreateRegs(IRType type)
	{
		let types = scope List<EVT>();
		CodeGenAnalysis.ComputeValueVTs(mTLI, mMF.DataLayout, type, types);
		Register first = default;
		for (let valueVT in types)
		{
			let registerVT = mTLI.GetRegisterType(valueVT);
			for (int i < mTLI.GetNumRegisters(valueVT))
			{
				let register = CreateReg(registerVT);
				if (!first.IsValid)
					first = register;
			}
		}
		return first;
	}

	public Register InitializeRegForValue(Value value)
	{
		// Tokens only connect calls.
		if (value.mType.IsToken)
			return default;
		let register = CreateRegs(value.mType);
		mValueMap[value] = register;
		return register;
	}

	/// The value that a virtual register belongs to, or null.
	public Value GetValueFromVirtualReg(Register register)
	{
		if (mRegisterToValue.IsEmpty)
		{
			let types = scope List<EVT>();
			for (let (value, first) in mValueMap)
			{
				types.Clear();
				CodeGenAnalysis.ComputeValueVTs(mTLI, mMF.DataLayout, value.mType, types);
				var next = first;
				for (let type in types)
				{
					for (int i < mTLI.GetNumRegisters(type))
					{
						mRegisterToValue[next] = value;
						next.mID++;
					}
				}
			}
		}
		return mRegisterToValue.TryGetValue(register, let value) ? value : null;
	}

	public void SetArgumentFrameIndex(Argument arg, int frameIndex) => mArgumentFrameIndices[arg] = frameIndex;
	public int? GetArgumentFrameIndex(Argument arg) => mArgumentFrameIndices.TryGetValue(arg, let index) ? (int?)index : null;

	// What is known about registers

	/// Null if nothing is known.
	public LiveOutInfo GetLiveOutRegInfo(Register register) => (mLiveOutInfo.TryGetValue(register, let info) && info.mIsValid) ? info : null;

	/// The same for a register that was made wider since.
	public LiveOutInfo GetLiveOutRegInfo(Register register, int bitWidth)
	{
		let info = GetLiveOutRegInfo(register);
		if ((info != null) && (bitWidth > info.mKnown.BitWidth))
		{
			info.mNumSignBits = 1;
			info.mKnown = info.mKnown.AnyExt(bitWidth);
		}
		return info;
	}

	LiveOutInfo GetOrAddInfo(Register register)
	{
		if (mLiveOutInfo.TryAdd(register, ?, let place))
			*place = new .();
		return *place;
	}

	public void AddLiveOutRegInfo(Register register, int signBits, KnownBits known)
	{
		if ((signBits == 1) && known.IsUnknown)
			return;
		let info = GetOrAddInfo(register);
		info.mNumSignBits = signBits;
		info.mKnown = known;
	}

	/// Meets what is known about all incoming values. All predecessors except for those on back edges have been lowered.
	public void ComputePHILiveOutRegInfo(PHINode phi)
	{
		if (!phi.mType.IsInteger)
			return;
		let layout = mMF.DataLayout;
		var type = mTLI.GetValueType(layout, phi.mType);
		let count = mTLI.GetNumRegisters(type);
		if ((count != 1) && layout.mBigEndian)
			return;
		type = mTLI.GetRegisterType(type);
		let bitWidth = type.Bits;
		if (!mValueMap.TryGetValue(phi, let first) || !first.IsValid)
			return;
		for (int i < count)
		{
			let info = GetOrAddInfo(.(first.mID + (uint32)i));
			for (int incoming < phi.NumIncoming)
			{
				let value = phi.GetIncomingValue(incoming);
				if ((value is UndefValue) || (value is ConstantExpr))
				{
					info.mNumSignBits = 1;
					info.mKnown = .(bitWidth);
					break;
				}
				int signBits;
				KnownBits known;
				if (let constant = value as ConstantInt)
				{
					let wide = mTLI.SignExtendConstant(constant) ? constant.mValue.SExt(bitWidth * count) : constant.mValue.ZExt(bitWidth * count);
					let part = wide.Extract(bitWidth, bitWidth * i);
					signBits = part.NumSignBits;
					known = KnownBits.MakeConstant(part);
				}
				else
				{
					LiveOutInfo source = null;
					if (mValueMap.TryGetValue(value, let sourceFirst) && sourceFirst.IsVirtual)
						source = GetLiveOutRegInfo(.(sourceFirst.mID + (uint32)i), bitWidth);
					if (source == null)
					{
						info.mIsValid = false;
						break;
					}
					signBits = source.mNumSignBits;
					known = source.mKnown;
				}
				if (incoming == 0)
				{
					info.mNumSignBits = signBits;
					info.mKnown = known;
					// Upstream copies this too.
					info.mIsValid = true;
				}
				else
				{
					info.mNumSignBits = Math.Min(info.mNumSignBits, signBits);
					info.mKnown = info.mKnown.IntersectWith(known);
				}
			}
		}
	}

	public void InvalidatePHILiveOutRegInfo(PHINode phi)
	{
		if (mValueMap.TryGetValue(phi, let register) && register.IsValid)
			GetOrAddInfo(register).mIsValid = false;
	}
}
