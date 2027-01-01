// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86MachineFunctionInfo.h
using System;
using System.Collections;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// What the x86 passes know about a function.
class X86MachineFunctionInfo : MachineFunctionInfo
{
	public enum AMXProgModel : uint8
	{
		case None, DirectReg, ManagedRA;
	}

	/// The function needs a frame pointer for another reason than its frame.
	public bool mForceFramePointer;
	/// Offset of the base pointer's slot from the frame pointer, 0 if it is not restored.
	public int32 mRestoreBasePointerOffset;
	/// Bytes of saved registers that pushes store.
	int32 mCalleeSavedFrameSize;
	/// Of arguments, which the function removes.
	public int32 mBytesToPopOnReturn;
	/// Frame indices, 0 if there are none.
	public int32 mReturnAddressIndex;
	/// Where the saved vector registers are in the frames of funclets, for their frame indices in the function.
	public Dictionary<int32, int32> mWinEHXMMSlots = new .() ~ delete _;
	/// Holds the frame pointer of functions with funclets and a base pointer, else 0.
	public int32 mSEHFramePointerSaveIndex;
	public bool mHasSEHFramePointerSave;
	public int32 mFrameAddressIndex;
	/// How much the return address moves for a tail call with more arguments than the function has.
	public int32 mTailCallReturnAddressDelta;
	/// The virtual register with the address of the returned structure.
	public Register mSRetReturnReg;
	public Register mGlobalBaseReg;
	public int32 mVarArgsFrameIndex;
	public int32 mRegSaveFrameIndex;
	public uint32 mVarArgsGPOffset;
	public uint32 mVarArgsFPOffset;
	public uint32 mArgumentStackSize;
	/// Accesses of thread local variables with the local dynamic model.
	public int32 mNumLocalDynamics;
	/// Arguments of some calls are pushed.
	public bool mHasPushSequences;
	public AMXProgModel mAMXProgModel;
	public bool mIsSplitCSR;
	public bool mUsesRedZone;
	public bool mHasDynAlloca;
	public bool mHasPreallocatedCall;
	public bool mHasSwiftAsyncContext;
	public bool mPadForPush2Pop2;
	public HashSet<Register> mCandidatesForPush2Pop2 = new .() ~ delete _;
	/// Pushes in the body change the CFA.
	public bool mHasCFIAdjustCfa;
	/// The instruction that saves the stack pointer for the rest of the function.
	public MachineInstr mStackPointerSave;
	public int? mSwiftAsyncContextFrameIndex;
	public Dictionary<Value, int> mPreallocatedIDs = new .() ~ delete _;
	public List<int64> mPreallocatedStackSizes = new .() ~ delete _;
	public List<List<int64>> mPreallocatedArgOffsets = new .() ~ DeleteContainerAndItems!(_);
	public bool mIsFPClobberedByCall;
	public bool mIsBPClobberedByCall;
	public bool mIsFPClobberedByInvoke;
	public bool mIsBPClobberedByInvoke;
	public List<ForwardedRegister> mForwardedMustTailRegs = new .() ~ delete _;

	static StringView[3] sAMXProgModels = .("None", "DirectReg", "ManagedRA");

	public override void MapYaml(BeefLLVM.Support.YamlIO io)
	{
		var model = (uint8)mAMXProgModel;
		io.Enum("amxProgModel", ref model, sAMXProgModels, false, true);
		mAMXProgModel = (.)model;
	}

	/// With the padding that push2 needs.
	public int32 CalleeSavedFrameSize
	{
		get => mCalleeSavedFrameSize + (mPadForPush2Pop2 ? 8 : 0);
		set => mCalleeSavedFrameSize = value;
	}

	/// The number of a preallocated call by its token.
	public int GetPreallocatedID(Value token)
	{
		if (mPreallocatedIDs.TryAdd(token, ?, let id))
		{
			*id = mPreallocatedIDs.Count - 1;
			mPreallocatedStackSizes.Add(0);
			mPreallocatedArgOffsets.Add(new .());
		}
		return *id;
	}
}
