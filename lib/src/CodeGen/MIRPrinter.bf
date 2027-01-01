// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MIRPrinter.cpp and the printing in MachineOperand.cpp, MachineBasicBlock.cpp and MachineInstr.cpp
using System;
using System.Collections;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Writes machine code as text that the parser of machine IR reads.
class MIRPrinter
{
	readonly MachineFunction mFunc;
	readonly TargetRegisterInfo mRegisterInfo;
	readonly TargetInstrInfo mInstrInfo;
	readonly MachineRegisterInfo mRegInfo;
	/// Writes values and metadata of IR.
	readonly AsmWriter mIR;
	String mOut;
	/// Leave out what the parser can find out.
	bool mSimplify;
	/// The form for people, which the parser does not read. See MachineFunctionPrinter.bf.
	bool mIsDump;

	/// ir has to know the numbers of the function.
	public this(MachineFunction func, AsmWriter ir, String out_, bool simplify = false)
	{
		mFunc = func;
		mRegisterInfo = func.mRegisterInfo;
		mInstrInfo = func.mInstrInfo;
		mRegInfo = func.mRegInfo;
		mIR = ir;
		mSimplify = simplify;
		SetOutput(out_);
	}

	/// Writes one instruction for a message.
	public static void PrintInst(MachineInstr inst, String out_)
	{
		let ir = AsmWriter.ForModule(inst.Func.mSource.mModule);
		defer delete ir;
		ir.EnterFunction(inst.Func.mSource);
		scope MIRPrinter(inst.Func, ir, out_) { mIsStandalone = true }.PrintInstr(inst);
	}

	void SetOutput(String out_)
	{
		mOut = out_;
		mIR.Output = out_;
	}

	/// Writes the module that the functions belong to.
	public static void PrintModule(Module module, String out_)
	{
		let text = scope String();
		module.ToString(text);
		YamlIO.WriteBlockDocument(text, out_);
	}

	/// Writes the document of one function. ir is made by AsmWriter.ForModule.
	public static void PrintFunction(MachineFunction func, AsmWriter ir, String out_, bool simplify)
	{
		ir.EnterFunction(func.mSource);
		for (let block in func.Blocks)
		{
			for (let inst in block.AllInstructions)
			{
				for (let memory in inst.MemOperands)
				{
					ir.AddNodeOfFunction(memory.mAAInfo.mTBAA);
					ir.AddNodeOfFunction(memory.mAAInfo.mTBAAStruct);
					ir.AddNodeOfFunction(memory.mAAInfo.mScope);
					ir.AddNodeOfFunction(memory.mAAInfo.mNoAlias);
				}
			}
		}
		let printer = scope MIRPrinter(func, ir, null, simplify);
		var text = scope MIRFunctionText();
		printer.Convert(text);
		scope YamlIO(out_, !simplify).Document(ref text);
	}

	YamlText RegisterText(MIRFunctionText text, Register register)
	{
		SetOutput(scope .());
		mRegisterInfo.PrintRegister(register, mOut);
		return text.Keep(mOut);
	}

	YamlText BlockText(MIRFunctionText text, MachineBasicBlock block)
	{
		SetOutput(scope .());
		block.PrintName(mOut);
		return text.Keep(mOut);
	}

	YamlText MetadataText(MIRFunctionText text, Metadata metadata)
	{
		SetOutput(scope .());
		mIR.WriteReference(metadata);
		return text.Keep(mOut);
	}

	void Convert(MIRFunctionText text)
	{
		let func = mFunc;
		text.mName = func.mSource.Name;
		text.mAlign = Math.Max(func.mAlign, 1);
		text.mExposesReturnsTwice = func.mExposesReturnsTwice;
		text.mHasWinCFI = func.mHasWinCFI;
		text.mCallsEHReturn = func.mCallsEHReturn;
		text.mCallsUnwindInit = func.mCallsUnwindInit;
		text.mHasEHContTarget = func.mHasEHContTarget;
		text.mHasEHScopes = func.mHasEHScopes;
		text.mHasEHFunclets = func.mHasEHFunclets;
		text.mHasFakeUses = func.mHasFakeUses;
		text.mIsOutlined = func.mIsOutlined;
		text.mUseDebugInstrRef = func.mUseDebugInstrRef;
		text.mLegalized = func.Has(.Legalized);
		text.mRegBankSelected = func.Has(.RegBankSelected);
		text.mSelected = func.Has(.Selected);
		text.mFailedISel = func.Has(.FailedISel);
		text.mFailsVerification = func.Has(.FailsVerification);
		text.mTracksDebugUserValues = func.Has(.TracksDebugUserValues);
		text.mTracksRegLiveness = func.Has(.TracksLiveness);
		text.mNoPHIs = func.Has(.NoPHIs);
		text.mIsSSA = func.Has(.IsSSA);
		text.mNoVRegs = func.Has(.NoVRegs);

		ConvertRegisters(text);
		ConvertFrame(text);
		ConvertStack(text);
		ConvertCalls(text);
		for (let entry in func.mDebugSubstitutions)
		{
			text.mDebugSubstitutions.Add(.() { mSourceInst = (.)entry.mSourceInst, mSourceOperand = (.)entry.mSourceOperand,
				mDestInst = (.)entry.mDestInst, mDestOperand = (.)entry.mDestOperand, mSubReg = (.)entry.mSubReg });
		}
		for (let entry in func.mConstantPool.mEntries)
		{
			SetOutput(scope .());
			mIR.WriteOperand(entry.mValue, true);
			text.mConstants.Add(.() { mID = .() { mValue = (.)@entry.Index }, mValue = text.Keep(mOut), mAlign = entry.mAlign });
		}
		if (func.mJumpTables != null)
		{
			text.mJumpTables.mKind = (.)func.mJumpTables.mKind;
			for (let table in func.mJumpTables.mTables)
			{
				MIRJumpTableEntry entry = .() { mID = .() { mValue = (.)@table.Index }, mBlocks = new .() };
				for (let block in table)
					entry.mBlocks.Add(BlockText(text, block));
				text.mJumpTables.mEntries.Add(entry);
			}
		}
		text.mTargetInfo.mInfo = func.mInfo;

		let body = scope String();
		SetOutput(body);
		for (let block in func.Blocks)
		{
			if (!body.IsEmpty)
				body.Append('\n');
			PrintBlock(block);
		}
		text.mBody = text.Keep(body);
		let definitions = scope List<String>();
		mIR.GetNodesOfFunction(definitions);
		for (let definition in definitions)
		{
			text.mMetadataNodes.Add(text.Keep(definition));
			delete definition;
		}
	}

	void ConvertRegisters(MIRFunctionText text)
	{
		for (int i < mRegInfo.NumVirtual)
		{
			let register = Register.Virtual(i);
			// Named ones are described where they are used.
			if (!mRegInfo.GetName(register).IsEmpty)
				continue;
			MIRRegister entry = .() { mID = .() { mValue = (.)i }, mFlags = new .() };
			SetOutput(scope .());
			PrintClassOrBank(register);
			entry.mClass = text.Keep(mOut);
			let hint = mRegInfo.GetSimpleHint(register);
			if (hint.IsValid)
				entry.mPreferred = RegisterText(text, hint);
			text.mRegisters.Add(entry);
		}
		for (let liveIn in mRegInfo.mLiveIns)
		{
			MIRLiveIn entry = .() { mRegister = RegisterText(text, liveIn.mPhysical) };
			if (liveIn.mVirtual.IsValid)
				entry.mVirtual = RegisterText(text, liveIn.mVirtual);
			text.mLiveIns.Add(entry);
		}
		if (mRegInfo.mHasUpdatedCSRs)
		{
			text.mHasCalleeSavedRegisters = true;
			for (let register in mRegInfo.CalleeSavedRegs)
				text.mCalleeSavedRegisters.Add(RegisterText(text, register));
		}
	}

	void ConvertFrame(MIRFunctionText text)
	{
		let frame = mFunc.mFrame;
		var result = ref text.mFrame;
		result.mIsFrameAddressTaken = frame.mIsFrameAddressTaken;
		result.mIsReturnAddressTaken = frame.mIsReturnAddressTaken;
		result.mHasStackMap = frame.mHasStackMap;
		result.mHasPatchPoint = frame.mHasPatchPoint;
		result.mStackSize = frame.mStackSize;
		result.mOffsetAdjustment = (int32)frame.mOffsetAdjustment;
		result.mMaxAlign = frame.mMaxAlign;
		result.mAdjustsStack = frame.mAdjustsStack;
		result.mHasCalls = frame.mHasCalls;
		result.mMaxCallFrameSize = frame.IsMaxCallFrameSizeKnown ? frame.MaxCallFrameSize : uint32.MaxValue;
		result.mCVBytesOfCalleeSavedRegisters = frame.mCVBytesOfCalleeSavedRegisters;
		result.mHasOpaqueSPAdjustment = frame.mHasOpaqueSPAdjustment;
		result.mHasVAStart = frame.mHasVAStart;
		result.mHasMustTailInVarArgFunc = frame.mHasMustTailInVarArgFunc;
		result.mHasTailCall = frame.mHasTailCall;
		result.mIsCalleeSavedInfoValid = frame.mIsCalleeSavedValid;
		result.mLocalFrameSize = (.)frame.mLocalFrameSize;
		ConvertPoints(text, frame.mSavePoints, result.mSavePoints);
		ConvertPoints(text, frame.mRestorePoints, result.mRestorePoints);
		if (frame.mStackProtectorIndex != -1)
			result.mStackProtector = StackText(text, frame.mStackProtectorIndex);
		if (frame.mFunctionContextIndex != -1)
			result.mFunctionContext = StackText(text, frame.mFunctionContextIndex);
	}

	YamlText StackText(MIRFunctionText text, int index)
	{
		SetOutput(scope .());
		PrintFrameIndex(index);
		return text.Keep(mOut);
	}

	void ConvertPoints(MIRFunctionText text, List<SaveRestorePoint> points, List<MIRSaveRestorePoint> result)
	{
		for (let point in points)
		{
			MIRSaveRestorePoint entry = .() { mPoint = BlockText(text, point.mBlock), mRegisters = new .() };
			for (let saved in point.mRegisters)
				entry.mRegisters.Add(RegisterText(text, saved.mRegister));
			entry.mRegisters.Sort(scope (a, b) => a.mText <=> b.mText);
			result.Add(entry);
		}
		result.Sort(scope (a, b) => a.mPoint.mText <=> b.mPoint.mText);
	}

	void ConvertStack(MIRFunctionText text)
	{
		let frame = mFunc.mFrame;
		// The place of each object in the lists. Dead ones are left out.
		let places = scope Dictionary<int, int>();
		for (int i = frame.IndexBegin; i < frame.IndexEnd; i++)
		{
			let object = ref frame[i];
			if (object.IsDead)
				continue;
			let isFixed = i < 0;
			MIRStackObject entry = .() { mIsFixed = isFixed, mID = .() { mValue = (.)(isFixed ? i - frame.IndexBegin : i) }, mOffset = object.mOffset,
				mSize = (.)object.mSize, mAlign = object.mAlign, mStackID = object.mStackID, mIsImmutable = frame.IsImmutable(i), mIsAliased = object.mIsAliased };
			if (object.mIsSpillSlot)
				entry.mType = MIRStackObject.cSpillSlot;
			else if (!isFixed && object.IsVariableSized)
				entry.mType = MIRStackObject.cVariableSized;
			if (!isFixed && (object.mAlloca != null) && object.mAlloca.HasName)
				entry.mName = object.mAlloca.Name;
			if (isFixed)
			{
				places[i] = text.mFixedStack.Count;
				text.mFixedStack.Add(.() { mObject = entry });
			}
			else
			{
				places[i] = text.mStack.Count;
				text.mStack.Add(entry);
			}
		}
		MIRStackObject* Find(int index)
		{
			if (!places.TryGetValue(index, let place))
				return null;
			return (index < 0) ? &text.mFixedStack[place].mObject : &text.mStack[place];
		}
		for (let saved in frame.mCalleeSaved)
		{
			if (saved.IsSpilledToReg)
				continue;
			let entry = Find(saved.mFrameIndex);
			if (entry == null)
				continue;
			entry.mCalleeSavedRegister = RegisterText(text, saved.mRegister);
			entry.mCalleeSavedRestored = saved.mIsRestored;
		}
		for (let (index, offset) in frame.mLocalObjects)
			Find(index).mLocalOffset = offset;
		for (let variable in mFunc.mVariables)
		{
			if (!variable.mIsInStackSlot)
			{
				text.mEntryValues.Add(.() { mRegister = RegisterText(text, variable.mRegister), mVariable = MetadataText(text, variable.mVariable),
					mExpression = MetadataText(text, variable.mExpression), mLocation = MetadataText(text, variable.mLocation) });
				continue;
			}
			let entry = Find(variable.mSlot);
			entry.mVariable = MetadataText(text, variable.mVariable);
			entry.mExpression = MetadataText(text, variable.mExpression);
			entry.mLocation = MetadataText(text, variable.mLocation);
		}
	}

	void ConvertCalls(MIRFunctionText text)
	{
		if (mFunc.mCallSites.IsEmpty && mFunc.mCalledGlobals.IsEmpty)
			return;
		let called = scope Dictionary<MachineInstr, int>();
		for (let entry in mFunc.mCalledGlobals)
			called[entry.mCall] = @entry.Index;
		for (let block in mFunc.Blocks)
		{
			int offset = 0;
			for (let inst in block.AllInstructions)
			{
				if (mFunc.mCallSites.TryGetValue(inst, let site))
				{
					MIRCallSite entry = .() { mBlock = (.)block.mNumber, mOffset = (.)offset, mArgRegs = new .(), mCalleeTypeIDs = new .() };
					for (let (register, argument) in site.mArgRegs)
						entry.mArgRegs.Add(.() { mArgument = (.)argument, mRegister = RegisterText(text, register) });
					entry.mCalleeTypeIDs.AddRange(site.mCalleeTypeIDs);
					text.mCallSites.Add(entry);
				}
				if (called.TryGetValue(inst, let index))
				{
					let (_, callee, flags) = mFunc.mCalledGlobals[index];
					text.mCalledGlobals.Add(.() { mBlock = (.)block.mNumber, mOffset = (.)offset, mCallee = callee.Name, mFlags = flags });
				}
				offset++;
			}
		}
		text.mCallSites.Sort(scope (a, b) => a.mBlock <=> b.mBlock);
		text.mCalledGlobals.Sort(scope (a, b) => a.mBlock <=> b.mBlock);
	}

	// Blocks

	/// The successors that the instructions name, in this order.
	public static void GuessSuccessors(MachineBasicBlock block, List<MachineBasicBlock> result, out bool fallsThrough)
	{
		let seen = scope HashSet<MachineBasicBlock>();
		for (let inst in block.Instructions)
		{
			if (inst.IsPHI)
				continue;
			for (let operand in inst.mOperands)
			{
				if (operand.IsBlock && seen.Add(operand.Block))
					result.Add(operand.Block);
			}
		}
		let last = block.LastNonDebug;
		fallsThrough = (last == null) || !last.IsBarrier;
	}

	static bool CanPredictSuccessors(MachineBasicBlock block)
	{
		let guessed = scope List<MachineBasicBlock>();
		GuessSuccessors(block, guessed, let fallsThrough);
		if (fallsThrough && (block.mNext != null) && !guessed.Contains(block.mNext))
			guessed.Add(block.mNext);
		if (guessed.Count != block.mSuccessors.Count)
			return false;
		for (int i < guessed.Count)
		{
			if (guessed[i] != block.mSuccessors[i])
				return false;
		}
		return true;
	}

	/// The first line of a block without the colon.
	public void PrintBlockName(MachineBasicBlock block)
	{
		mOut.AppendF($"bb.{block.mNumber}");
		bool hasAttributes = false;
		void Attribute()
		{
			mOut.Append(hasAttributes ? ", " : " (");
			hasAttributes = true;
		}
		if (let source = block.mSource)
		{
			if (source.HasName)
				mOut.Append(".", source.Name);
			else
			{
				Attribute();
				mOut.Append("%ir-block.");
				mIR.WriteBlockName(source);
			}
		}
		if (block.mIsMachineBlockAddressTaken)
		{
			Attribute();
			mOut.Append("machine-block-address-taken");
		}
		if (block.mAddressTakenSource != null)
		{
			Attribute();
			mOut.Append("ir-block-address-taken %ir-block.");
			if (block.mAddressTakenSource.HasName)
				mOut.Append(block.mAddressTakenSource.Name);
			else
				mIR.WriteBlockName(block.mAddressTakenSource);
		}
		if (block.mIsEHPad)
		{
			Attribute();
			mOut.Append("landing-pad");
		}
		if (block.mIsInlineAsmBrIndirectTarget)
		{
			Attribute();
			mOut.Append("inlineasm-br-indirect-target");
		}
		if (block.mIsEHFuncletEntry)
		{
			Attribute();
			mOut.Append("ehfunclet-entry");
		}
		if (block.mIsEHScopeEntry)
		{
			Attribute();
			mOut.Append("ehscope-entry");
		}
		if (block.mAlign != 1)
		{
			Attribute();
			mOut.AppendF($"align {block.mAlign}");
		}
		if (block.mSection != .(.Default))
		{
			Attribute();
			mOut.Append("bbsections ");
			switch (block.mSection.mType)
			{
			case .Exception: mOut.Append("Exception");
			case .Cold: mOut.Append("Cold");
			default: block.mSection.mNumber.ToString(mOut);
			}
		}
		if (block.mUniqueID.HasValue)
		{
			Attribute();
			mOut.AppendF($"bb_id {block.mUniqueID.Value.mBase}");
			if (block.mUniqueID.Value.mClone != 0)
				mOut.AppendF($" {block.mUniqueID.Value.mClone}");
		}
		if (block.mCallFrameSize != 0)
		{
			Attribute();
			mOut.AppendF($"call-frame-size {block.mCallFrameSize}");
		}
		if (hasAttributes)
			mOut.Append(')');
	}

	public void PrintBlock(MachineBasicBlock block)
	{
		PrintBlockName(block);
		mOut.Append(":\n");
		bool hasLines = false;
		// The parser takes a block without a list for one that falls through, so an empty list may have to be written too.
		let canPredict = block.CanPredictBranchProbabilities;
		if ((!block.mSuccessors.IsEmpty && !mSimplify) || !canPredict || !CanPredictSuccessors(block))
		{
			mOut.Append("  successors:");
			for (let successor in block.mSuccessors)
			{
				mOut.Append((@successor.Index == 0) ? " " : ", ");
				successor.PrintName(mOut);
				if (!mSimplify || !canPredict)
					mOut.AppendF($"(0x{block.GetSuccessorProbability(@successor.Index).Numerator:x8})");
			}
			mOut.Append('\n');
			hasLines = true;
		}
		if (!block.mLiveIns.IsEmpty)
		{
			mOut.Append("  liveins: ");
			for (let liveIn in block.mLiveIns)
			{
				if (@liveIn.Index > 0)
					mOut.Append(", ");
				mRegisterInfo.PrintRegister(liveIn.mRegister, mOut);
				if (liveIn.mLanes != LaneBitmask.MaxValue)
					mOut.AppendF($":0x{liveIn.mLanes:X16}");
			}
			mOut.Append('\n');
			hasLines = true;
		}
		if (hasLines && !block.IsEmpty)
			mOut.Append('\n');
		bool isInBundle = false;
		for (let inst in block.AllInstructions)
		{
			if (isInBundle && !inst.IsInsideBundle)
			{
				mOut.Append("  }\n");
				isInBundle = false;
			}
			mOut.Append(isInBundle ? "    " : "  ");
			PrintInstr(inst);
			if (!isInBundle && inst.IsBundledWithSucc)
			{
				mOut.Append(" {");
				isInBundle = true;
			}
			mOut.Append('\n');
		}
		if (isInBundle)
			mOut.Append("  }\n");
	}

	// Instructions

	static (MachineInstr.Flags mFlag, StringView mName)[?] sFlags = .((.FrameSetup, "frame-setup "), (.FrameDestroy, "frame-destroy "), (.FmNoNans, "nnan "),
		(.FmNoInfs, "ninf "), (.FmNsz, "nsz "), (.FmArcp, "arcp "), (.FmContract, "contract "), (.FmAfn, "afn "), (.FmReassoc, "reassoc "),
		(.NoUWrap, "nuw "), (.NoSWrap, "nsw "), (.IsExact, "exact "), (.NoFPExcept, "nofpexcept "), (.NoMerge, "nomerge "),
		(.Unpredictable, "unpredictable "), (.NoConvergent, "noconvergent "), (.NonNeg, "nneg "), (.Disjoint, "disjoint "), (.NoUSWrap, "nusw "),
		(.SameSign, "samesign "), (.InBounds, "inbounds "));

	public void PrintInstr(MachineInstr inst)
	{
		uint8 printedTypes = 0;
		let withTies = mIsDump || inst.HasComplexTies;
		int index = 0;
		for (; index < inst.NumOperands; index++)
		{
			let operand = ref inst[index];
			if (!operand.IsDef || operand.IsImplicit)
				break;
			if (index > 0)
				mOut.Append(", ");
			PrintOperand(inst, index, false, withTies, GetTypeToPrint(inst, index, ref printedTypes));
		}
		if (index > 0)
			mOut.Append(" = ");
		for (let (flag, name) in sFlags)
		{
			if (inst.HasFlag(flag) && (!mIsDump || ((flag != .Unpredictable) && (flag != .NoConvergent))))
				mOut.Append(name);
		}
		mOut.Append(mInstrInfo.GetName(inst.Opcode));
		bool isFirst = true;
		void Separate(StringView keyword = "")
		{
			mOut.Append(isFirst ? " " : ", ", keyword);
			isFirst = false;
		}
		int groupEnd = -1, groups = 0;
		if (mIsDump && inst.IsInlineAsm && (inst.NumOperands >= InlineAsmFlag.cFirstOperand))
		{
			mOut.Append(' ');
			PrintOperand(inst, 0);
			DumpAsmExtraInfo(inst[InlineAsmFlag.cExtraInfo].Imm);
			isFirst = false;
			index = groupEnd = InlineAsmFlag.cFirstOperand;
		}
		for (; index < inst.NumOperands; index++)
		{
			if ((index == groupEnd) && inst[index].IsImm)
			{
				Separate();
				groupEnd += 1 + DumpAsmFlag(inst[index].Imm, groups++);
				continue;
			}
			if (mIsDump && DumpDebugName(inst, index, scope [&] () => { Separate(); }))
				continue;
			Separate();
			PrintOperand(inst, index, true, withTies, GetTypeToPrint(inst, index, ref printedTypes));
		}
		if (inst.PreSymbol != null)
		{
			Separate("pre-instr-symbol ");
			PrintSymbol(inst.PreSymbol);
		}
		if (inst.PostSymbol != null)
		{
			Separate("post-instr-symbol ");
			PrintSymbol(inst.PostSymbol);
		}
		if (inst.HeapAllocMarker != null)
		{
			Separate("heap-alloc-marker ");
			mIR.WriteReference(inst.HeapAllocMarker);
		}
		if (inst.PCSections != null)
		{
			Separate("pcsections ");
			mIR.WriteReference(inst.PCSections);
		}
		if (inst.MMRA != null)
		{
			Separate("mmra ");
			mIR.WriteReference(inst.MMRA);
		}
		if (inst.CFIType != 0)
		{
			Separate("cfi-type ");
			inst.CFIType.ToString(mOut);
		}
		if (inst.DeactivationSymbol != null)
		{
			Separate("deactivation-symbol ");
			PrintIRValue(inst.DeactivationSymbol);
		}
		if (inst.mDebugInstrNum != 0)
		{
			Separate("debug-instr-number ");
			inst.mDebugInstrNum.ToString(mOut);
		}
		if (inst.mDebugLoc != null)
		{
			Separate("debug-location ");
			mIR.WriteReference(inst.mDebugLoc);
		}
		for (let memory in inst.MemOperands)
		{
			mOut.Append((@memory.Index == 0) ? " :: " : ", ");
			PrintMemOperand(memory);
		}
		if (mIsDump)
			DumpDebugLoc(inst);
	}

	/// The type of a generic register operand, unless an earlier operand shows it already.
	LLT GetTypeToPrint(MachineInstr inst, int index, ref uint8 printedTypes)
	{
		if (!inst[index].IsReg)
			return .None;
		let type = mRegInfo.GetType(inst[index].Reg);
		if (inst.IsVariadic || (index >= inst.NumExplicitOperands) || (index >= inst.mDesc.NumOperands))
			return type;
		// OPERAND_GENERIC_0 is 6.
		let generic = (int)inst.mDesc.mOperands[index].mType - 6;
		if ((generic < 0) || (generic > 5))
			return type;
		if (((printedTypes >> generic) & 1) != 0)
			return .None;
		if (type.IsValid)
			printedTypes |= (uint8)(1 << generic);
		return type;
	}

	static bool IsSubRegIndexOperand(MachineInstr inst, int index)
	{
		switch (inst.Opcode)
		{
		case TargetOpcode.EXTRACT_SUBREG: return index == 2;
		case TargetOpcode.INSERT_SUBREG, TargetOpcode.SUBREG_TO_REG: return index == 3;
		case TargetOpcode.REG_SEQUENCE: return (index > 1) && (index % 2 == 0);
		default: return false;
		}
	}

	/// Whether only an instruction is printed, so that nothing else tells the classes of registers.
	bool mIsStandalone;

	/// The class or bank of a virtual register in lower case, "_" for none.
	void PrintClassOrBank(Register register)
	{
		if (let regClass = mRegInfo.GetClass(register))
			TargetRegisterInfo.AppendLower(regClass.mName, mOut);
		else if (let bank = mRegInfo.GetBank(register))
			TargetRegisterInfo.AppendLower(bank.mName, mOut);
		else
			mOut.Append('_');
	}

	public void PrintOperand(MachineInstr inst, int index, bool withDef = true, bool withTies = true, LLT type = default)
	{
		let operand = ref inst[index];
		if (operand.IsImm && IsSubRegIndexOperand(inst, index))
		{
			PrintTargetFlags(operand.TargetFlags);
			mOut.Append("%subreg.");
			if ((operand.Imm > 0) && (operand.Imm < mRegisterInfo.NumSubRegIndices))
				mOut.Append(mRegisterInfo.GetSubRegIndexName((.)operand.Imm));
			else
				operand.Imm.ToString(mOut);
			return;
		}
		if (operand.IsFrameIndex)
		{
			PrintFrameIndex(operand.Index);
			return;
		}
		if (operand.IsRegMask)
		{
			PrintRegisterMask(operand.Mask);
			return;
		}
		let tied = (withTies && operand.IsTied && !operand.IsDef) ? inst.FindTiedOperand(index) : -1;
		PrintOperand(operand, withDef, tied, type);
		PrintComment(inst, index);
	}

	void PrintOperand(in MachineOperand operand, bool withDef, int tied, LLT type)
	{
		PrintTargetFlags(operand.TargetFlags);
		switch (operand.mKind)
		{
		case .Register:
			let register = operand.Reg;
			if (operand.IsImplicit)
				mOut.Append(operand.IsDef ? "implicit-def " : "implicit ");
			else if (withDef && operand.IsDef)
				mOut.Append("def ");
			if (operand.IsInternalRead)
				mOut.Append("internal ");
			if (operand.IsDead)
				mOut.Append("dead ");
			if (operand.IsKill)
				mOut.Append("killed ");
			if (operand.IsUndef)
				mOut.Append("undef ");
			if (operand.IsEarlyClobber)
				mOut.Append("early-clobber ");
			if (register.IsPhysical && operand.IsRenamable)
				mOut.Append("renamable ");
			PrintRegister(register);
			if (operand.SubReg != 0)
				mOut.Append(".", mRegisterInfo.GetSubRegIndexName(operand.SubReg));
			if (register.IsVirtual && (mIsDump || mIsStandalone || !withDef || mRegInfo.HasNoDefs(register)))
			{
				mOut.Append(':');
				PrintClassOrBank(register);
			}
			if (tied >= 0)
				mOut.AppendF($"(tied-def {tied})");
			if (type.IsValid)
				mOut.AppendF($"({type})");
		case .Immediate: operand.Imm.ToString(mOut);
		case .CImmediate: mIR.WriteOperand(operand.CImm, true);
		case .FPImmediate: mIR.WriteOperand(operand.FPImm, true);
		case .Block: operand.Block.PrintName(mOut);
		case .FrameIndex: PrintFrameIndex(operand.Index);
		case .ConstantPoolIndex:
			mOut.AppendF($"%const.{operand.Index}");
			PrintOffset(operand.Offset);
		case .TargetIndex:
			StringView name = "<unknown>";
			for (let (index, indexName) in mInstrInfo.TargetIndices)
			{
				if (index == operand.Index)
					name = indexName;
			}
			mOut.AppendF($"target-index({name})");
			PrintOffset(operand.Offset);
		case .JumpTable: mOut.AppendF($"%jump-table.{operand.Index}");
		case .ExternalSymbol:
			mOut.Append('&');
			AsmWriter.AppendName(operand.SymbolName, mOut);
			PrintOffset(operand.Offset);
		case .Global:
			mIR.WriteOperand(operand.Global, false);
			PrintOffset(operand.Offset);
		case .BlockAddress:
			mOut.Append("blockaddress(");
			mIR.WriteOperand(operand.BlockAddress.Func, false);
			mOut.Append(", %ir-block.");
			mIR.WriteBlockName(operand.BlockAddress.Block);
			mOut.Append(')');
			PrintOffset(operand.Offset);
		case .RegisterMask: PrintRegisterMask(operand.Mask);
		case .RegisterLiveOut:
			mOut.Append("liveout(");
			PrintRegisters(operand.Mask, ", ");
			mOut.Append(')');
		case .Metadata: mIR.WriteReference(operand.Metadata);
		case .Symbol: PrintSymbol(operand.Symbol);
		case .DbgInstrRef: mOut.AppendF($"dbg-instr-ref({operand.InstrRef.inst}, {operand.InstrRef.operand})");
		case .CFIIndex: PrintCFI(mFunc.mFrameInstructions[operand.Index]);
		case .IntrinsicID: mOut.AppendF($"intrinsic(@{Intrinsic.Get((IntrinsicID)operand.Index).mName})");
		case .Predicate:
			let predicate = (CmpPredicate)operand.Index;
			mOut.AppendF($"{predicate.IsInt ? "int" : "float"}pred({predicate.Name})");
		case .ShuffleMask:
			mOut.Append("shufflemask(");
			for (let element in operand.Shuffle)
			{
				if (@element.Index > 0)
					mOut.Append(", ");
				if (element == -1)
					mOut.Append("undef");
				else
					element.ToString(mOut);
			}
			mOut.Append(')');
		case .LaneMask: mOut.AppendF($"lanemask(0x{operand.Lanes:X16})");
		case .Asm: Runtime.FatalError("inline assembly from the simple instruction selector has no text");
		}
	}

	void PrintRegister(Register register)
	{
		let name = register.IsVirtual ? mRegInfo.GetName(register) : "";
		if (name.IsEmpty)
			mRegisterInfo.PrintRegister(register, mOut);
		else
			mOut.Append("%", name);
	}

	void PrintRegisters(uint8* mask, StringView separator)
	{
		bool isFirst = true;
		for (int i < mRegisterInfo.NumRegisters)
		{
			if ((mask[i >> 3] & (1 << (i & 7))) == 0)
				continue;
			if (!isFirst)
				mOut.Append(separator);
			isFirst = false;
			mRegisterInfo.PrintRegister(Register((.)i), mOut);
		}
	}

	void PrintRegisterMask(uint8* mask)
	{
		if (mIsDump)
		{
			DumpRegisterMask(mask);
			return;
		}
		for (int i < mRegisterInfo.NumMasks)
		{
			let (name, known) = mRegisterInfo.GetMask(i);
			if (known == mask)
			{
				TargetRegisterInfo.AppendLower(name, mOut);
				return;
			}
		}
		mOut.Append("CustomRegMask(");
		PrintRegisters(mask, ",");
		mOut.Append(')');
	}

	void PrintSymbol(MCSymbol symbol)
	{
		mOut.Append("<mcsymbol ", symbol.mName, ">");
	}

	void PrintFrameIndex(int index)
	{
		let frame = mFunc.mFrame;
		if (index < 0)
		{
			mOut.AppendF($"%fixed-stack.{index - frame.IndexBegin}");
			return;
		}
		mOut.AppendF($"%stack.{index}");
		let alloca = frame.IsValidIndex(index) ? frame[index].mAlloca : null;
		if ((alloca != null) && alloca.HasName)
			mOut.Append(".", alloca.Name);
	}

	void PrintOffset(int64 offset)
	{
		if (offset < 0)
			mOut.AppendF($" - {(uint64)(-offset)}");
		else if (offset > 0)
			mOut.AppendF($" + {offset}");
	}

	void PrintTargetFlags(uint16 flags)
	{
		if (flags == 0)
			return;
		let direct = flags & mInstrInfo.DirectTargetFlagMask;
		var bits = (uint16)(flags & ~mInstrInfo.DirectTargetFlagMask);
		mOut.Append("target-flags(");
		if (direct != 0)
		{
			StringView found = "<unknown target flag>";
			for (let (flag, name) in mInstrInfo.DirectTargetFlags)
			{
				if (flag == direct)
					found = name;
			}
			mOut.Append(found);
		}
		bool needsComma = direct != 0;
		for (let (flag, name) in mInstrInfo.BitmaskTargetFlags)
		{
			if ((bits & flag) != flag)
				continue;
			mOut.Append(needsComma ? ", " : "", name);
			needsComma = true;
			bits &= ~flag;
		}
		if (bits != 0)
			mOut.Append(needsComma ? ", " : "", "<unknown bitmask target flag>");
		mOut.Append(") ");
	}

	/// Explains the numbers in inline assembly.
	void PrintComment(MachineInstr inst, int index)
	{
		if (!inst.IsInlineAsm || mIsDump)
			return;
		if (index == InlineAsmFlag.cExtraInfo)
		{
			let extra = inst[index].Imm;
			bool any = false;
			void Flag(bool isSet, StringView name)
			{
				if (isSet)
					mOut.Append(any ? " " : " /* ", name);
				any |= isSet;
			}
			Flag((extra & InlineAsmFlag.cExtraHasSideEffects) != 0, "sideeffect");
			Flag((extra & InlineAsmFlag.cExtraMayLoad) != 0, "mayload");
			Flag((extra & InlineAsmFlag.cExtraMayStore) != 0, "maystore");
			Flag((extra & InlineAsmFlag.cExtraIsConvergent) != 0, "isconvergent");
			Flag((extra & InlineAsmFlag.cExtraIsAlignStack) != 0, "alignstack");
			Flag((extra & InlineAsmFlag.cExtraMayUnwind) != 0, "unwind");
			// Upstream compares the flag with the number of the dialect, which never is the one of Intel's.
			Flag((extra & InlineAsmFlag.cExtraIntelDialect) == 0, "attdialect");
			if (any)
				mOut.Append(" */");
			return;
		}
		if ((index < InlineAsmFlag.cFirstOperand) || (inst.FindInlineAsmFlag(index) != index))
			return;
		let flag = InlineAsmFlag(inst[index].Imm);
		mOut.Append(" /* ", flag.KindName);
		if ((flag.mKind != .Imm) && !flag.IsMem && (flag.RegClass >= 0))
			mOut.Append(":", mRegisterInfo.GetRegClass(flag.RegClass).mName);
		if (flag.IsMem)
			mOut.Append(":", flag.MemConstraintName);
		if (!flag.IsMem && (flag.MatchedGroup >= 0))
			mOut.AppendF($" tiedto:${flag.MatchedGroup}");
		if (((flag.mKind == .RegUse) || flag.IsRegDef) && flag.MayBeFolded)
			mOut.Append(" foldable");
		mOut.Append(" */");
	}

	void PrintCFI(MCCFIInstruction cfi)
	{
		void Register(int number)
		{
			let register = mRegisterInfo.GetRegisterFromDwarf(number);
			if (register != 0)
				mRegisterInfo.PrintRegister(register, mOut);
			else
				mOut.Append("<badreg>");
		}
		void Start(StringView name)
		{
			mOut.Append(name);
			if (cfi.mLabel != null)
				PrintSymbol(cfi.mLabel);
		}
		switch (cfi.mOperation)
		{
		case .SameValue:
			Start("same_value ");
			Register(cfi.mRegister);
		case .RememberState: Start("remember_state ");
		case .RestoreState: Start("restore_state ");
		case .Offset:
			Start("offset ");
			Register(cfi.mRegister);
			mOut.AppendF($", {cfi.mOffset}");
		case .DefCfaRegister:
			Start("def_cfa_register ");
			Register(cfi.mRegister);
		case .DefCfaOffset:
			Start("def_cfa_offset ");
			cfi.mOffset.ToString(mOut);
		case .DefCfa:
			Start("def_cfa ");
			Register(cfi.mRegister);
			mOut.AppendF($", {cfi.mOffset}");
		case .RelOffset:
			Start("rel_offset ");
			Register(cfi.mRegister);
			mOut.AppendF($", {cfi.mOffset}");
		case .AdjustCfaOffset:
			Start("adjust_cfa_offset ");
			cfi.mOffset.ToString(mOut);
		case .Restore:
			Start("restore ");
			Register(cfi.mRegister);
		case .Escape:
			Start("escape ");
			for (let value in cfi.mBytes)
				mOut.AppendF($"{(@value.Index > 0) ? ", " : ""}0x{value:x2}");
		case .Undefined:
			Start("undefined ");
			Register(cfi.mRegister);
		case .Register:
			Start("register ");
			Register(cfi.mRegister);
			mOut.Append(", ");
			Register(cfi.mRegister2);
		default: mOut.Append("<unserializable cfi directive>");
		}
	}

	void PrintIRValue(Value value)
	{
		if (value is GlobalValue)
			mIR.WriteOperand(value, false);
		else if (value is Constant)
		{
			mOut.Append('`');
			mIR.WriteOperand(value, true);
			mOut.Append('`');
		}
		else
		{
			mOut.Append("%ir.");
			if (value.HasName)
				AsmWriter.AppendName(value.Name, mOut);
			else
			{
				let slot = mIR.GetLocalSlot(value);
				if (slot < 0)
					mOut.Append("<badref>");
				else
					slot.ToString(mOut);
			}
		}
	}

	public void PrintMemOperand(MachineMemOperand memory)
	{
		mOut.Append('(');
		if (memory.IsVolatile)
			mOut.Append("volatile ");
		if (memory.IsNonTemporal)
			mOut.Append("non-temporal ");
		if (memory.IsDereferenceable)
			mOut.Append("dereferenceable ");
		if (memory.IsInvariant)
			mOut.Append("invariant ");
		if ((memory.mFlags & (.Target1 | .Target2 | .Target3 | .Target4)) != 0)
			CodeGenError.Fatal("flags of the target on a memory operand are not supported yet");
		if (memory.IsLoad)
			mOut.Append("load ");
		if (memory.IsStore)
			mOut.Append("store ");
		if (memory.mSyncScope != null)
		{
			mOut.Append("syncscope(\"");
			StringExtras.AppendEscaped(mOut, memory.mSyncScope);
			mOut.Append("\") ");
		}
		if (memory.mOrdering != .NotAtomic)
			mOut.Append(memory.mOrdering.Name, " ");
		if (memory.mFailureOrdering != .NotAtomic)
			mOut.Append(memory.mFailureOrdering.Name, " ");
		if (memory.mType.IsValid)
			mOut.AppendF($"({memory.mType})");
		else
			mOut.Append("unknown-size");
		StringView direction = (memory.IsLoad && memory.IsStore) ? " on " : memory.IsLoad ? " from " : " into ";
		if (memory.Value != null)
		{
			mOut.Append(direction);
			PrintIRValue(memory.Value);
		}
		else if (let pseudo = memory.PseudoValue)
		{
			mOut.Append(direction);
			switch (pseudo.mKind)
			{
			case .Stack: mOut.Append("stack");
			case .GOT: mOut.Append("got");
			case .JumpTable: mOut.Append("jump-table");
			case .ConstantPool: mOut.Append("constant-pool");
			case .FixedStack: PrintFrameIndex(pseudo.mFrameIndex);
			case .GlobalValueCallEntry:
				mOut.Append("call-entry ");
				mIR.WriteOperand(pseudo.mGlobal, false);
			case .ExternalSymbolCallEntry:
				mOut.Append("call-entry &");
				AsmWriter.AppendName(pseudo.mSymbol, mOut);
			}
		}
		else if (memory.Offset != 0)
			mOut.Append(direction, "unknown-address");
		PrintOffset(memory.Offset);
		if (!memory.mType.IsValid || ((memory.mType.Bytes != 0) && (memory.Align != (uint64)memory.mType.Bytes)))
			mOut.AppendF($", align {memory.Align}");
		if (memory.Align != memory.mBaseAlign)
			mOut.AppendF($", basealign {memory.mBaseAlign}");
		void Node(StringView name, MDNode node)
		{
			if (node == null)
				return;
			mOut.Append(", !", name, " ");
			mIR.WriteReference(node);
		}
		Node("tbaa", memory.mAAInfo.mTBAA);
		Node("alias.scope", memory.mAAInfo.mScope);
		Node("noalias", memory.mAAInfo.mNoAlias);
		Node("noalias.addrspace", memory.mAAInfo.mNoAliasAddrSpace);
		Node("range", memory.mRanges);
		if (memory.AddressSpace != 0)
			mOut.AppendF($", addrspace {memory.AddressSpace}");
		mOut.Append(')');
	}
}
