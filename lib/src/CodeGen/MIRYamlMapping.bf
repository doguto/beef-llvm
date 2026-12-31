// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/CodeGen/MIRYamlMapping.h
using System;
using System.Collections;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// A number that something else refers to. There is a place only when reading.
struct MIRNumber
{
	public uint32 mValue;
	public int mPos;
}

struct MIRRegister : IYamlMapping
{
	public MIRNumber mID;
	public YamlText mClass;
	public YamlText mPreferred;
	public List<YamlText> mFlags;

	public bool IsFlow => true;
	public void Map(YamlIO io) mut
	{
		mFlags = mFlags ?? new .();
		io.ID("id", ref mID.mValue, ref mID.mPos);
		io.Text("class", ref mClass, true);
		io.Text("preferred-register", ref mPreferred);
		io.Texts("flags", mFlags, true, mFlags.IsEmpty);
	}
}

struct MIRLiveIn : IYamlMapping
{
	public YamlText mRegister;
	public YamlText mVirtual;

	public bool IsFlow => true;
	public void Map(YamlIO io) mut
	{
		io.Text("reg", ref mRegister, true);
		io.Text("virtual-reg", ref mVirtual);
	}
}

struct MIRStackObject : IYamlMapping
{
	public const uint8 cSpillSlot = 1;
	public const uint8 cVariableSized = 2;
	static StringView[3] sTypes = .("default", "spill-slot", "variable-sized");
	/// TargetStackID. Numbers without a name are not used.
	static StringView[6] sStackIDs = .("default", "sgpr-spill", "scalable-vector", "wasm-local", "scalable-predicate-vector", "noalloc");

	public bool mIsFixed;
	public MIRNumber mID;
	public YamlText mName;
	public uint8 mType;
	public int64 mOffset;
	public uint64 mSize;
	/// 0 if not given.
	public uint64 mAlign;
	public uint8 mStackID;
	public bool mIsImmutable;
	public bool mIsAliased;
	public YamlText mCalleeSavedRegister;
	public bool mCalleeSavedRestored = true;
	public int64? mLocalOffset;
	public YamlText mVariable;
	public YamlText mExpression;
	public YamlText mLocation;

	public bool IsFlow => true;
	public void Map(YamlIO io) mut
	{
		io.ID("id", ref mID.mValue, ref mID.mPos);
		if (!mIsFixed)
			io.Text("name", ref mName);
		io.Enum("type", ref mType, .(&sTypes, mIsFixed ? 2 : 3));
		io.Int("offset", ref mOffset);
		if (mIsFixed || (mType != cVariableSized))
			io.UInt("size", ref mSize, 0, uint64.MaxValue, !mIsFixed);
		io.Align("alignment", ref mAlign);
		// The number of noalloc is 255.
		var stackID = (mStackID == 255) ? (uint8)5 : mStackID;
		io.Enum("stack-id", ref stackID, sStackIDs);
		mStackID = (stackID == 5) ? 255 : stackID;
		if (mIsFixed && (mType != cSpillSlot))
		{
			io.Bool("isImmutable", ref mIsImmutable);
			io.Bool("isAliased", ref mIsAliased);
		}
		io.Text("callee-saved-register", ref mCalleeSavedRegister);
		io.Bool("callee-saved-restored", ref mCalleeSavedRestored, true);
		if (!mIsFixed)
			io.Int("local-offset", ref mLocalOffset);
		io.Text("debug-info-variable", ref mVariable);
		io.Text("debug-info-expression", ref mExpression);
		io.Text("debug-info-location", ref mLocation);
	}
}

struct MIRFixedStackObject : IYamlMapping
{
	public MIRStackObject mObject = .() { mIsFixed = true };

	public bool IsFlow => true;
	public void Map(YamlIO io) mut => mObject.Map(io);
}

struct MIREntryValue : IYamlMapping
{
	public YamlText mRegister;
	public YamlText mVariable;
	public YamlText mExpression;
	public YamlText mLocation;

	public bool IsFlow => true;
	public void Map(YamlIO io) mut
	{
		io.Text("entry-value-register", ref mRegister, true);
		io.Text("debug-info-variable", ref mVariable, true);
		io.Text("debug-info-expression", ref mExpression, true);
		io.Text("debug-info-location", ref mLocation, true);
	}
}

struct MIRArgRegPair : IYamlMapping
{
	public uint64 mArgument;
	public YamlText mRegister;

	public bool IsFlow => true;
	public void Map(YamlIO io) mut
	{
		io.UInt("arg", ref mArgument, 0, uint16.MaxValue, true);
		io.Text("reg", ref mRegister, true);
	}
}

struct MIRCallSite : IYamlMapping
{
	public uint64 mBlock;
	/// Counts the instructions in the block, bundled ones too.
	public uint64 mOffset;
	public List<MIRArgRegPair> mArgRegs;
	public List<uint64> mCalleeTypeIDs;

	public bool IsFlow => true;
	public void Map(YamlIO io) mut
	{
		mArgRegs = mArgRegs ?? new .();
		mCalleeTypeIDs = mCalleeTypeIDs ?? new .();
		io.UInt("bb", ref mBlock, 0, uint32.MaxValue, true);
		io.UInt("offset", ref mOffset, 0, uint32.MaxValue, true);
		io.List("fwdArgRegs", mArgRegs);
		io.Numbers("calleeTypeIds", mCalleeTypeIDs);
	}
}

struct MIRDebugSubstitution : IYamlMapping
{
	public uint64 mSourceInst;
	public uint64 mSourceOperand;
	public uint64 mDestInst;
	public uint64 mDestOperand;
	public uint64 mSubReg;

	public bool IsFlow => true;
	public void Map(YamlIO io) mut
	{
		io.UInt("srcinst", ref mSourceInst, 0, uint32.MaxValue, true);
		io.UInt("srcop", ref mSourceOperand, 0, uint32.MaxValue, true);
		io.UInt("dstinst", ref mDestInst, 0, uint32.MaxValue, true);
		io.UInt("dstop", ref mDestOperand, 0, uint32.MaxValue, true);
		io.UInt("subreg", ref mSubReg, 0, uint32.MaxValue, true);
	}
}

struct MIRConstant : IYamlMapping
{
	public MIRNumber mID;
	public YamlText mValue;
	public uint64 mAlign;
	public bool mIsTargetSpecific;

	public bool IsFlow => false;
	public void Map(YamlIO io) mut
	{
		io.ID("id", ref mID.mValue, ref mID.mPos);
		io.Text("value", ref mValue);
		io.Align("alignment", ref mAlign);
		io.Bool("isTargetSpecific", ref mIsTargetSpecific);
	}
}

struct MIRJumpTableEntry : IYamlMapping
{
	public MIRNumber mID;
	public List<YamlText> mBlocks;

	public bool IsFlow => false;
	public void Map(YamlIO io) mut
	{
		mBlocks = mBlocks ?? new .();
		io.ID("id", ref mID.mValue, ref mID.mPos);
		io.Texts("blocks", mBlocks, true, mBlocks.IsEmpty);
	}
}

struct MIRJumpTables : IYamlMapping
{
	static StringView[7] sKinds = .("block-address", "gp-rel64-block-address", "gp-rel32-block-address", "label-difference32",
		"label-difference64", "inline", "custom32");

	/// MachineJumpTableInfo.EntryKind
	public uint8 mKind = 6;
	public List<MIRJumpTableEntry> mEntries;

	public bool IsFlow => false;
	public void Map(YamlIO io) mut
	{
		io.Enum("kind", ref mKind, sKinds, true);
		io.List("entries", mEntries);
	}
}

struct MIRCalledGlobal : IYamlMapping
{
	public uint64 mBlock;
	public uint64 mOffset;
	public YamlText mCallee;
	public uint64 mFlags;

	public bool IsFlow => false;
	public void Map(YamlIO io) mut
	{
		io.UInt("bb", ref mBlock, 0, uint32.MaxValue, true);
		io.UInt("offset", ref mOffset, 0, uint32.MaxValue, true);
		io.Text("callee", ref mCallee, true);
		io.UInt("flags", ref mFlags, 0, uint32.MaxValue, true);
	}
}

struct MIRSaveRestorePoint : IYamlMapping
{
	public YamlText mPoint;
	public List<YamlText> mRegisters;

	public bool IsFlow => false;
	public void Map(YamlIO io) mut
	{
		mRegisters = mRegisters ?? new .();
		io.Text("point", ref mPoint, true);
		io.Texts("registers", mRegisters, false, mRegisters.IsEmpty);
	}
}

struct MIRFrameInfo : IYamlMapping
{
	public bool mIsFrameAddressTaken;
	public bool mIsReturnAddressTaken;
	public bool mHasStackMap;
	public bool mHasPatchPoint;
	public uint64 mStackSize;
	public int64 mOffsetAdjustment;
	public uint64 mMaxAlign;
	public bool mAdjustsStack;
	public bool mHasCalls;
	public YamlText mStackProtector;
	public YamlText mFunctionContext;
	/// uint32.MaxValue if it is not known yet.
	public uint64 mMaxCallFrameSize = uint32.MaxValue;
	public uint64 mCVBytesOfCalleeSavedRegisters;
	public bool mHasOpaqueSPAdjustment;
	public bool mHasVAStart;
	public bool mHasMustTailInVarArgFunc;
	public bool mHasTailCall;
	public bool mIsCalleeSavedInfoValid;
	public uint64 mLocalFrameSize;
	public List<MIRSaveRestorePoint> mSavePoints;
	public List<MIRSaveRestorePoint> mRestorePoints;

	public bool IsDefault => !mIsFrameAddressTaken && !mIsReturnAddressTaken && !mHasStackMap && !mHasPatchPoint && (mStackSize == 0) &&
		(mOffsetAdjustment == 0) && (mMaxAlign == 0) && !mAdjustsStack && !mHasCalls && mStackProtector.IsEmpty && mFunctionContext.IsEmpty &&
		(mMaxCallFrameSize == uint32.MaxValue) && (mCVBytesOfCalleeSavedRegisters == 0) && !mHasOpaqueSPAdjustment && !mHasVAStart &&
		!mHasMustTailInVarArgFunc && !mHasTailCall && !mIsCalleeSavedInfoValid && (mLocalFrameSize == 0) && mSavePoints.IsEmpty && mRestorePoints.IsEmpty;

	public bool IsFlow => false;
	public void Map(YamlIO io) mut
	{
		io.Bool("isFrameAddressTaken", ref mIsFrameAddressTaken);
		io.Bool("isReturnAddressTaken", ref mIsReturnAddressTaken);
		io.Bool("hasStackMap", ref mHasStackMap);
		io.Bool("hasPatchPoint", ref mHasPatchPoint);
		io.UInt("stackSize", ref mStackSize, 0, uint64.MaxValue);
		io.Int("offsetAdjustment", ref mOffsetAdjustment, int32.MinValue, int32.MaxValue);
		io.UInt("maxAlignment", ref mMaxAlign);
		io.Bool("adjustsStack", ref mAdjustsStack);
		io.Bool("hasCalls", ref mHasCalls);
		io.Text("stackProtector", ref mStackProtector);
		io.Text("functionContext", ref mFunctionContext);
		io.UInt("maxCallFrameSize", ref mMaxCallFrameSize, uint32.MaxValue);
		io.UInt("cvBytesOfCalleeSavedRegisters", ref mCVBytesOfCalleeSavedRegisters);
		io.Bool("hasOpaqueSPAdjustment", ref mHasOpaqueSPAdjustment);
		io.Bool("hasVAStart", ref mHasVAStart);
		io.Bool("hasMustTailInVarArgFunc", ref mHasMustTailInVarArgFunc);
		io.Bool("hasTailCall", ref mHasTailCall);
		io.Bool("isCalleeSavedInfoValid", ref mIsCalleeSavedInfoValid);
		io.UInt("localFrameSize", ref mLocalFrameSize);
		io.List("savePoint", mSavePoints, false);
		io.List("restorePoint", mRestorePoints, false);
	}
}

/// What the target adds.
struct MIRTargetInfo : IYamlMapping
{
	public MachineFunctionInfo mInfo;

	public bool IsFlow => false;
	public void Map(YamlIO io) mut => mInfo?.MapYaml(io);
}

/// A machine function as it stands in a file. Lists inside of entries belong to mLists.
class MIRFunctionText : IYamlMapping
{
	public YamlText mName;
	public uint64 mAlign;
	public bool mExposesReturnsTwice;
	public bool mLegalized;
	public bool mRegBankSelected;
	public bool mSelected;
	public bool mFailedISel;
	public bool mTracksRegLiveness;
	public bool mHasWinCFI;
	/// Null if the parser has to find out.
	public bool? mNoPHIs;
	public bool? mIsSSA;
	public bool? mNoVRegs;
	public bool? mHasFakeUses;
	public bool mCallsEHReturn;
	public bool mCallsUnwindInit;
	public bool mHasEHContTarget;
	public bool mHasEHScopes;
	public bool mHasEHFunclets;
	public bool mIsOutlined;
	public bool mUseDebugInstrRef;
	public bool mFailsVerification;
	public bool mTracksDebugUserValues;
	public List<MIRRegister> mRegisters = new .() ~ { for (let entry in _) delete entry.mFlags; delete _; };
	public List<MIRLiveIn> mLiveIns = new .() ~ delete _;
	public bool mHasCalleeSavedRegisters;
	public List<YamlText> mCalleeSavedRegisters = new .() ~ delete _;
	public MIRFrameInfo mFrame = .() ~ { DeletePoints(_.mSavePoints); DeletePoints(_.mRestorePoints); };
	public List<MIRFixedStackObject> mFixedStack = new .() ~ delete _;
	public List<MIRStackObject> mStack = new .() ~ delete _;
	public List<MIREntryValue> mEntryValues = new .() ~ delete _;
	public List<MIRCallSite> mCallSites = new .() ~ { for (let entry in _) { delete entry.mArgRegs; delete entry.mCalleeTypeIDs; } delete _; };
	public List<MIRDebugSubstitution> mDebugSubstitutions = new .() ~ delete _;
	public List<MIRConstant> mConstants = new .() ~ delete _;
	public MIRTargetInfo mTargetInfo;
	public MIRJumpTables mJumpTables = .() ~ { for (let entry in _.mEntries) delete entry.mBlocks; delete _.mEntries; };
	public List<YamlText> mMetadataNodes = new .() ~ delete _;
	public List<MIRCalledGlobal> mCalledGlobals = new .() ~ delete _;
	public YamlText mBody;

	/// Holds texts when writing.
	public BumpAllocator mAlloc = new .() ~ delete _;

	public this()
	{
		mFrame.mSavePoints = new .();
		mFrame.mRestorePoints = new .();
		mJumpTables.mEntries = new .();
	}

	static void DeletePoints(List<MIRSaveRestorePoint> points)
	{
		for (let point in points)
			delete point.mRegisters;
		delete points;
	}

	/// Copies text to memory that lives as long as this.
	public YamlText Keep(StringView text) => .((StringView)new:mAlloc String(text));

	public bool IsFlow => false;
	public void Map(YamlIO io)
	{
		io.Text("name", ref mName, true);
		io.Align("alignment", ref mAlign);
		io.Bool("exposesReturnsTwice", ref mExposesReturnsTwice);
		io.Bool("legalized", ref mLegalized);
		io.Bool("regBankSelected", ref mRegBankSelected);
		io.Bool("selected", ref mSelected);
		io.Bool("failedISel", ref mFailedISel);
		io.Bool("tracksRegLiveness", ref mTracksRegLiveness);
		io.Bool("hasWinCFI", ref mHasWinCFI);
		io.Bool("noPhis", ref mNoPHIs);
		io.Bool("isSSA", ref mIsSSA);
		io.Bool("noVRegs", ref mNoVRegs);
		io.Bool("hasFakeUses", ref mHasFakeUses);
		io.Bool("callsEHReturn", ref mCallsEHReturn);
		io.Bool("callsUnwindInit", ref mCallsUnwindInit);
		io.Bool("hasEHContTarget", ref mHasEHContTarget);
		io.Bool("hasEHScopes", ref mHasEHScopes);
		io.Bool("hasEHFunclets", ref mHasEHFunclets);
		io.Bool("isOutlined", ref mIsOutlined);
		io.Bool("debugInstrRef", ref mUseDebugInstrRef);
		io.Bool("failsVerification", ref mFailsVerification);
		io.Bool("tracksDebugUserValues", ref mTracksDebugUserValues);
		io.List("registers", mRegisters);
		io.List("liveins", mLiveIns);
		if (!io.IsOutput || mHasCalleeSavedRegisters)
		{
			if (io.HasKey("calleeSavedRegisters"))
				mHasCalleeSavedRegisters = true;
			io.Texts("calleeSavedRegisters", mCalleeSavedRegisters, true, false);
		}
		io.Map("frameInfo", ref mFrame, mFrame.IsDefault);
		io.List("fixedStack", mFixedStack);
		io.List("stack", mStack);
		io.List("entry_values", mEntryValues);
		io.List("callSites", mCallSites);
		io.List("debugValueSubstitutions", mDebugSubstitutions);
		io.List("constants", mConstants);
		io.Map("machineFunctionInfo", ref mTargetInfo);
		if (!io.IsOutput || !mJumpTables.mEntries.IsEmpty)
			io.Map("jumpTable", ref mJumpTables);
		if (!io.IsOutput || !mMetadataNodes.IsEmpty)
			io.Texts("machineMetadataNodes", mMetadataNodes, false, false);
		if (!io.IsOutput || !mCalledGlobals.IsEmpty)
			io.List("calledGlobals", mCalledGlobals);
		io.Block("body", ref mBody);
	}
}
