// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/MIRParser/MIRParser.cpp
using System;
using System.Collections;
using BeefLLVM.AsmParser;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// Reads a file with a module and its machine functions.
class MIRParser
{
	readonly Context mContext;
	readonly StringView mSource;
	readonly StringView mName;
	/// Gets messages with their places.
	readonly String mErrors;
	YamlParser mYaml ~ delete _;
	/// The document that is being read.
	YamlNode mDocument ~ delete _;
	IRSlots mSlots = new .() ~ delete _;
	bool mHasNoIR;
	MIRTargetNames mNames ~ delete _;
	AsmWriter mNumbers ~ delete _;

	/// Whether the target wants information about call sites. Without it a file must not have any.
	public bool mWithCallSites;
	/// Called for functions that the parser makes because the file has no IR for them.
	public delegate void(IRFunction func) mOnCreateFunction ~ delete _;

	/// source has to live until the functions are read.
	public this(Context context, StringView source, StringView name, String errors)
	{
		mContext = context;
		mSource = source;
		mName = name;
		mErrors = errors;
		mYaml = new .(source);
	}

	// Errors, all functions return false for them

	bool Fail(StringView message)
	{
		mErrors.Append(mErrors.IsEmpty ? "" : "\n", mName, ": ", message);
		return false;
	}

	static int CountLines(StringView text)
	{
		int count = 0;
		for (let c in text.RawChars)
			count += (c == '\n') ? 1 : 0;
		return count;
	}

	bool Fail(int pos, StringView message)
	{
		let before = mSource.Substring(0, Math.Clamp(pos, 0, mSource.Length));
		let lineStart = before.LastIndexOf('\n') + 1;
		return Fail(CountLines(before) + 1, before.Length - lineStart + 1, message);
	}

	bool Fail(int line, int column, StringView message)
	{
		mErrors.AppendF($"{mErrors.IsEmpty ? "" : "\n"}{mName}:{line}:{column}: {message}");
		return false;
	}

	/// For an error in a text that stands in one line of the file.
	bool Fail(MIParser parser, YamlText source)
	{
		let isQuoted = mSource[source.mPos] == '\'';
		return Fail(source.mPos + parser.ErrorPos + (isQuoted ? 1 : 0), parser.Error);
	}

	/// For an error in the body.
	bool FailInBody(MIParser parser, YamlText body)
	{
		let before = body.mText.Substring(0, parser.ErrorPos);
		let line = CountLines(before);
		let column = before.Length - (before.LastIndexOf('\n') + 1);
		// The text lacks the indentation of the file.
		int indent = 0;
		while ((body.mPos + indent < mSource.Length) && (mSource[body.mPos + indent] == ' '))
			indent++;
		return Fail(CountLines(mSource.Substring(0, body.mPos)) + 1 + line, column + indent + 1, parser.Error);
	}

	/// The document behind the current one. False at the end and after errors.
	bool NextDocument()
	{
		delete mDocument;
		mDocument = mYaml.NextDocument();
		if (mYaml.Failed)
			Fail(mYaml.mErrorPos, mYaml.mError);
		return mDocument != null;
	}

	/// Reads the module that the file starts with, or makes an empty one. The caller owns it.
	public Result<Module> ParseModule(TargetLayout targetLayout)
	{
		if (!NextDocument())
		{
			if (!mErrors.IsEmpty)
				return .Err;
			mHasNoIR = true;
		}
		else if (mDocument.mKind == .BlockScalar)
		{
			let error = scope String();
			let text = mDocument.mText;
			// The lines have the numbers they have in the file.
			let line = CountLines(mSource.Substring(0, mDocument.mPos));
			let padded = scope String(line + text.Length);
			padded.Append('\n', line);
			padded.Append(text);
			if (!(LLParser.Parse(mContext, padded, mName, error, targetLayout, mSlots) case .Ok(let module)))
			{
				mErrors.Append(error);
				return .Err;
			}
			if (!NextDocument() && !mErrors.IsEmpty)
			{
				delete module;
				return .Err;
			}
			return module;
		}
		else
			mHasNoIR = true;
		let module = new Module(mContext, mName);
		if (targetLayout != null)
		{
			let layout = scope String();
			targetLayout("", layout);
			module.mDataLayout.Parse(layout, mErrors).IgnoreError();
		}
		mSlots.mModule = module;
		return module;
	}

	/// Reads the machine functions behind the module.
	public bool ParseFunctions(MachineModuleInfo info)
	{
		if (mDocument == null)
			return true;
		repeat
		{
			if (!ParseFunction(info))
				return false;
		}
		while (NextDocument());
		return mErrors.IsEmpty;
	}

	/// Stands for a function that has machine code only.
	IRFunction CreateDummyFunction(Module module, StringView name)
	{
		let func = module.AddFunction(name, mContext.GetFunction(mContext.VoidType, .()));
		func.AddBlock("entry").Insert(Instruction.CreateUnreachable(mContext));
		mOnCreateFunction?.Invoke(func);
		return func;
	}

	bool ParseFunction(MachineModuleInfo info)
	{
		if (mDocument.mKind != .Mapping)
			return Fail(mDocument.mPos, "not a mapping");
		// The target can only read its part once there is a function.
		let nameNode = mDocument.Find("name");
		MachineFunction func = null;
		if ((nameNode != null) && nameNode.IsScalar)
		{
			let name = nameNode.mText;
			var source = info.mModule.GetNamed(name) as IRFunction;
			if (source == null)
			{
				if (!mHasNoIR)
					return Fail(scope $"function '{name}' isn't defined in the provided LLVM IR");
				source = CreateDummyFunction(info.mModule, name);
			}
			if (info.Get(source) != null)
				return Fail(scope $"redefinition of machine function '{name}'");
			func = info.GetOrCreate(source);
		}
		var text = scope MIRFunctionText();
		text.mTargetInfo.mInfo = func?.mInfo;
		let io = scope YamlIO(mDocument);
		io.Document(ref text);
		if (io.Failed)
			return Fail(io.mErrorPos, io.mError);
		if (func == null)
			return Fail(mDocument.mPos, "a machine function needs a name");
		if (mNames == null)
			mNames = new .(func.mSubtarget);
		if (mNumbers == null)
			mNumbers = AsmWriter.ForModule(info.mModule);
		let machineNodes = scope List<uint64>();
		let result = Initialize(func, text, machineNodes);
		for (let id in machineNodes)
			mSlots.mNodes.Remove(id);
		return result;
	}

	bool Initialize(MachineFunction func, MIRFunctionText text, List<uint64> machineNodes)
	{
		func.mAlign = Math.Max(text.mAlign, 1);
		func.mExposesReturnsTwice = text.mExposesReturnsTwice;
		func.mHasWinCFI = text.mHasWinCFI;
		func.mCallsEHReturn = text.mCallsEHReturn;
		func.mCallsUnwindInit = text.mCallsUnwindInit;
		func.mHasEHContTarget = text.mHasEHContTarget;
		func.mHasEHScopes = text.mHasEHScopes;
		func.mHasEHFunclets = text.mHasEHFunclets;
		func.mIsOutlined = text.mIsOutlined;
		func.SetProperty(.Legalized, text.mLegalized);
		func.SetProperty(.RegBankSelected, text.mRegBankSelected);
		func.SetProperty(.Selected, text.mSelected);
		func.SetProperty(.FailedISel, text.mFailedISel);
		func.SetProperty(.FailsVerification, text.mFailsVerification);
		func.SetProperty(.TracksDebugUserValues, text.mTracksDebugUserValues);
		func.SetProperty(.TracksLiveness, text.mTracksRegLiveness);

		let parser = scope MIParser(func, mNames, mSlots, mNumbers);
		if (!ParseRegisters(parser, text) || !ParseConstants(parser, text) || !ParseMachineNodes(text, machineNodes))
			return false;
		if (!parser.ParseBlockDefinitions(text.mBody.mText))
			return FailInBody(parser, text.mBody);
		if (func.mHasSections)
			func.AssignSectionEnds();
		if (!ParseFrame(parser, text) || !ParseJumpTables(parser, text))
			return false;
		if (!parser.ParseInstructions(text.mBody.mText))
			return FailInBody(parser, text.mBody);
		if (!SetupRegisters(parser))
			return false;
		func.mRegInfo.FreezeReservedRegs();
		if (!ComputeProperties(func, text) || !ParseCalls(parser, text))
			return false;
		for (let block in func.Blocks)
		{
			for (let inst in block.AllInstructions)
				func.mDebugInstrCount = Math.Max(func.mDebugInstrCount, inst.mDebugInstrNum);
		}
		for (let entry in text.mDebugSubstitutions)
		{
			func.mDebugSubstitutions.Add(.() { mSourceInst = (.)entry.mSourceInst, mSourceOperand = (.)entry.mSourceOperand,
				mDestInst = (.)entry.mDestInst, mDestOperand = (.)entry.mDestOperand, mSubReg = (.)entry.mSubReg });
		}
		func.mUseDebugInstrRef = text.mUseDebugInstrRef;
		return MachineVerifier.Verify(func, mErrors);
	}

	bool ParseRegisters(MIParser parser, MIRFunctionText text)
	{
		for (let entry in text.mRegisters)
		{
			let info = parser.GetVirtual(entry.mID.mValue);
			if (info.mIsExplicit)
				return Fail(entry.mID.mPos, scope $"redefinition of virtual register '%{entry.mID.mValue}'");
			info.mIsExplicit = true;
			let name = entry.mClass.mText;
			if (name == "_")
				info.mKind = .Generic;
			else if (mNames.mClasses.TryGetValue(name, out info.mClass))
				info.mKind = .Normal;
			else if (mNames.mBanks.TryGetValue(name, out info.mBank))
				info.mKind = .Bank;
			else
				return Fail(entry.mClass.mPos, scope $"use of undefined register class or register bank '{name}'");
			if (!entry.mPreferred.IsEmpty)
			{
				if (info.mKind != .Normal)
					return Fail(entry.mClass.mPos, "preferred register can only be set for normal vregs");
				if (!parser.ParseRegisterAlone(entry.mPreferred.mText, out info.mPreferred))
					return Fail(parser, entry.mPreferred);
			}
			for (let flag in entry.mFlags)
				return Fail(flag.mPos, scope $"use of undefined register flag '{flag.mText}'");
		}
		let regInfo = parser.mFunc.mRegInfo;
		for (let entry in text.mLiveIns)
		{
			if (!parser.ParseNamedRegisterAlone(entry.mRegister.mText, let register))
				return Fail(parser, entry.mRegister);
			MIRVirtualRegister info = null;
			if (!entry.mVirtual.IsEmpty && !parser.ParseVirtualRegisterAlone(entry.mVirtual.mText, out info))
				return Fail(parser, entry.mVirtual);
			regInfo.mLiveIns.Add(.() { mPhysical = register, mVirtual = (info != null) ? info.mRegister : .None });
		}
		if (text.mHasCalleeSavedRegisters)
		{
			let registers = scope List<MCRegister>();
			for (let entry in text.mCalleeSavedRegisters)
			{
				if (!parser.ParseNamedRegisterAlone(entry.mText, let register))
					return Fail(parser, entry);
				registers.Add(register);
			}
			regInfo.SetCalleeSavedRegs(registers);
		}
		return true;
	}

	/// Gives the virtual registers what is known once all instructions are read.
	bool SetupRegisters(MIParser parser)
	{
		let func = parser.mFunc;
		let errors = scope List<String>();
		defer { ClearAndDeleteItems!(errors); }
		void Setup(MIRVirtualRegister info, StringView name)
		{
			switch (info.mKind)
			{
			case .Unknown:
				errors.Add(new $"Cannot determine class/bank of virtual register {name} in function '{func.mSource.Name}'");
			case .Normal:
				if (!info.mClass.mAllocatable)
				{
					errors.Add(new $"Cannot use non-allocatable class '{info.mClass.mName}' for virtual register {name} in function '{func.mSource.Name}'");
					return;
				}
				func.mRegInfo.SetClass(info.mRegister, info.mClass);
				if (info.mPreferred.IsValid)
					func.mRegInfo.SetSimpleHint(info.mRegister, info.mPreferred);
			case .Generic:
			case .Bank: func.mRegInfo.SetBank(info.mRegister, info.mBank);
			}
		}
		for (let (name, info) in parser.mNamedVirtual)
			Setup(info, name);
		for (let (number, info) in parser.mVirtual)
			Setup(info, scope $"{number}");
		for (let block in func.Blocks)
		{
			for (let inst in block.AllInstructions)
			{
				for (let operand in inst.mOperands)
				{
					if (operand.IsRegMask)
						func.mRegInfo.AddPhysRegsUsedFromMask(operand.Mask);
				}
			}
		}
		if (errors.IsEmpty)
			return true;
		errors.Sort(scope (a, b) => String.Compare(a, b, false));
		for (let error in errors)
			Fail(error);
		return false;
	}

	bool ParseConstants(MIParser parser, MIRFunctionText text)
	{
		let pool = parser.mFunc.mConstantPool;
		for (let entry in text.mConstants)
		{
			if (entry.mIsTargetSpecific)
				return Fail(entry.mValue.mPos, "Can't parse target-specific constant pool entries yet");
			let part = scope LLParser.Part(entry.mValue.mText, mSlots);
			let value = part.ParseConstant();
			if (value == null)
				return Fail(entry.mValue.mPos + part.ErrorPos + ((mSource[entry.mValue.mPos] == '\'') ? 1 : 0), part.Message);
			let align = (entry.mAlign != 0) ? entry.mAlign : parser.mFunc.DataLayout.PreferredAlign(value.mType);
			if (!parser.mConstants.TryAdd(entry.mID.mValue, pool.GetIndex(value, align)))
				return Fail(entry.mID.mPos, scope $"redefinition of constant pool item '%const.{entry.mID.mValue}'");
		}
		return true;
	}

	/// Metadata that only this function has. Its numbers are in added.
	bool ParseMachineNodes(MIRFunctionText text, List<uint64> added)
	{
		if (text.mMetadataNodes.IsEmpty)
			return true;
		// They may refer to each other in any order.
		let all = scope String();
		for (let entry in text.mMetadataNodes)
			all.Append(entry.mText, "\n");
		let part = scope LLParser.Part(all, mSlots);
		if (part.ParseNodeDefinitions(added))
			return true;
		var pos = part.ErrorPos;
		for (let entry in text.mMetadataNodes)
		{
			if (pos <= entry.mText.Length)
				return Fail(entry.mPos + pos + ((mSource[entry.mPos] == '\'') ? 1 : 0), part.Message);
			pos -= entry.mText.Length + 1;
		}
		return Fail(part.Message);
	}

	bool ParseJumpTables(MIParser parser, MIRFunctionText text)
	{
		if (text.mJumpTables.mEntries.IsEmpty)
			return true;
		let tables = parser.mFunc.GetOrCreateJumpTables((.)text.mJumpTables.mKind);
		for (let entry in text.mJumpTables.mEntries)
		{
			let blocks = new List<MachineBasicBlock>();
			let index = tables.Add(blocks);
			for (let source in entry.mBlocks)
			{
				if (!parser.ParseBlockAlone(source.mText, let block))
					return Fail(parser, source);
				blocks.Add(block);
			}
			if (!parser.mJumpTables.TryAdd(entry.mID.mValue, index))
				return Fail(entry.mID.mPos, scope $"redefinition of jump table entry '%jump-table.{entry.mID.mValue}'");
		}
		return true;
	}

	// The frame

	bool ParseFrame(MIParser parser, MIRFunctionText text)
	{
		let func = parser.mFunc;
		let frame = func.mFrame;
		let source = ref text.mFrame;
		frame.mIsFrameAddressTaken = source.mIsFrameAddressTaken;
		frame.mIsReturnAddressTaken = source.mIsReturnAddressTaken;
		frame.mHasStackMap = source.mHasStackMap;
		frame.mHasPatchPoint = source.mHasPatchPoint;
		frame.mStackSize = source.mStackSize;
		frame.mOffsetAdjustment = source.mOffsetAdjustment;
		if (source.mMaxAlign != 0)
			frame.EnsureMaxAlign(source.mMaxAlign);
		frame.mAdjustsStack = source.mAdjustsStack;
		frame.mHasCalls = source.mHasCalls;
		if (source.mMaxCallFrameSize != uint32.MaxValue)
			frame.MaxCallFrameSize = (.)source.mMaxCallFrameSize;
		frame.mCVBytesOfCalleeSavedRegisters = (.)source.mCVBytesOfCalleeSavedRegisters;
		frame.mHasOpaqueSPAdjustment = source.mHasOpaqueSPAdjustment;
		frame.mHasVAStart = source.mHasVAStart;
		frame.mHasMustTailInVarArgFunc = source.mHasMustTailInVarArgFunc;
		frame.mHasTailCall = source.mHasTailCall;
		frame.mIsCalleeSavedValid = source.mIsCalleeSavedInfoValid;
		frame.mLocalFrameSize = (.)source.mLocalFrameSize;
		if (!ParsePoints(parser, source.mSavePoints, frame.mSavePoints) || !ParsePoints(parser, source.mRestorePoints, frame.mRestorePoints))
			return false;

		for (let entry in text.mFixedStack)
		{
			let object = entry.mObject;
			let index = (object.mType == MIRStackObject.cSpillSlot) ? frame.CreateFixedSpillObject((.)object.mSize, object.mOffset) :
				frame.CreateFixedObject((.)object.mSize, object.mOffset, object.mIsImmutable, object.mIsAliased);
			if (!CheckStackID(object))
				return false;
			frame[index].mStackID = object.mStackID;
			frame.SetObjectAlign(index, Math.Max(object.mAlign, 1));
			if (!parser.mFixedStackObjects.TryAdd(object.mID.mValue, index))
				return Fail(object.mID.mPos, scope $"redefinition of fixed stack object '%fixed-stack.{object.mID.mValue}'");
			if (!ParseCalleeSaved(parser, object, index) || !ParseObjectVariable(func, parser, object, index))
				return false;
		}
		for (let entry in text.mEntryValues)
		{
			if (!parser.ParseNamedRegisterAlone(entry.mRegister.mText, let register))
				return Fail(parser, entry.mRegister);
			if (!ParseVariable(parser, entry.mVariable, entry.mExpression, entry.mLocation, let variable, let expression, let location))
				return false;
			if ((variable != null) || (expression != null) || (location != null))
				func.mVariables.Add(.() { mVariable = variable, mExpression = expression, mLocation = location, mRegister = register });
		}
		for (let object in text.mStack)
		{
			AllocaInst alloca = null;
			if (!object.mName.IsEmpty)
			{
				alloca = func.mSource.mSymbols.Lookup(object.mName.mText) as AllocaInst;
				if (alloca == null)
					return Fail(object.mName.mPos, scope $"alloca instruction named '{object.mName.mText}' isn't defined in the function '{func.mSource.Name}'");
			}
			if (!CheckStackID(object))
				return false;
			let align = Math.Max(object.mAlign, 1);
			let index = (object.mType == MIRStackObject.cVariableSized) ? frame.CreateVariableSizedObject(align, alloca) :
				frame.CreateObject((.)object.mSize, align, object.mType == MIRStackObject.cSpillSlot, alloca, object.mStackID);
			frame[index].mOffset = object.mOffset;
			if (!parser.mStackObjects.TryAdd(object.mID.mValue, index))
				return Fail(object.mID.mPos, scope $"redefinition of stack object '%stack.{object.mID.mValue}'");
			if (!ParseCalleeSaved(parser, object, index))
				return false;
			if (object.mLocalOffset.HasValue)
			{
				frame.mLocalObjects.Add(((.)index, object.mLocalOffset.Value));
				frame[index].mIsPreAllocated = true;
			}
			if (!ParseObjectVariable(func, parser, object, index))
				return false;
		}
		if (!frame.mCalleeSaved.IsEmpty)
			frame.mIsCalleeSavedValid = true;
		if (!source.mStackProtector.IsEmpty && !parser.ParseStackObjectAlone(source.mStackProtector.mText, out frame.mStackProtectorIndex))
			return Fail(parser, source.mStackProtector);
		if (!source.mFunctionContext.IsEmpty && !parser.ParseStackObjectAlone(source.mFunctionContext.mText, out frame.mFunctionContextIndex))
			return Fail(parser, source.mFunctionContext);
		return true;
	}

	bool ParsePoints(MIParser parser, List<MIRSaveRestorePoint> source, List<SaveRestorePoint> result)
	{
		for (let entry in source)
		{
			if (!parser.ParseBlockAlone(entry.mPoint.mText, let block))
				return Fail(parser, entry.mPoint);
			let point = new SaveRestorePoint(block);
			result.Add(point);
			for (let text in entry.mRegisters)
			{
				if (!parser.ParseNamedRegisterAlone(text.mText, let register))
					return Fail(parser, text);
				point.mRegisters.Add(.(register));
			}
		}
		return true;
	}

	/// No target so far has places other than the default.
	bool CheckStackID(MIRStackObject object)
	{
		return (object.mStackID == 0) || (object.mStackID == 255) || Fail(object.mID.mPos, "StackID is not supported by target");
	}

	bool ParseCalleeSaved(MIParser parser, MIRStackObject object, int index)
	{
		if (object.mCalleeSavedRegister.IsEmpty)
			return true;
		if (!parser.ParseNamedRegisterAlone(object.mCalleeSavedRegister.mText, let register))
			return Fail(parser, object.mCalleeSavedRegister);
		var saved = CalleeSavedInfo(register, index);
		saved.mIsRestored = object.mCalleeSavedRestored;
		parser.mFunc.mFrame.mCalleeSaved.Add(saved);
		return true;
	}

	bool ParseNode(MIParser parser, YamlText source, StringView kind, out MDNode node)
	{
		node = null;
		if (source.IsEmpty)
			return true;
		if (!parser.ParseNodeAlone(source.mText, out node))
			return Fail(parser, source);
		if ((node.mKind == null) || (node.mKind.mName != kind))
			return Fail(source.mPos, scope $"expected a reference to a '{kind}' metadata node");
		return true;
	}

	bool ParseVariable(MIParser parser, YamlText variable, YamlText expression, YamlText location, out MDNode variableNode, out MDNode expressionNode,
		out MDNode locationNode)
	{
		expressionNode = locationNode = null;
		return ParseNode(parser, variable, "DILocalVariable", out variableNode) && ParseNode(parser, expression, "DIExpression", out expressionNode) &&
			ParseNode(parser, location, "DILocation", out locationNode);
	}

	bool ParseObjectVariable(MachineFunction func, MIParser parser, MIRStackObject object, int index)
	{
		if (!ParseVariable(parser, object.mVariable, object.mExpression, object.mLocation, let variable, let expression, let location))
			return false;
		if ((variable != null) || (expression != null) || (location != null))
			func.mVariables.Add(.() { mVariable = variable, mExpression = expression, mLocation = location, mIsInStackSlot = true, mSlot = (.)index });
		return true;
	}

	// What can be computed once the instructions are there

	static bool IsSSA(MachineRegisterInfo regInfo)
	{
		for (int i < regInfo.NumVirtual)
		{
			let defs = regInfo.Defs(.Virtual(i));
			if (!defs.IsEmpty && (!defs.IsSingle || (defs.First.SubReg != 0)))
				return false;
		}
		return true;
	}

	bool ComputeProperties(MachineFunction func, MIRFunctionText text)
	{
		bool hasPHI = false, hasFakeUses = false, hasTies = false, areTiesRewritten = true;
		for (let block in func.Blocks)
		{
			for (let inst in block.AllInstructions)
			{
				hasPHI |= inst.IsPHI;
				func.mHasInlineAsm |= inst.IsInlineAsm;
				hasFakeUses |= inst.Opcode == TargetOpcode.FAKE_USE;
				for (int i < inst.NumOperands)
				{
					let operand = ref inst[i];
					if (!operand.IsUse || !operand.Reg.IsValid || !operand.IsTied)
						continue;
					hasTies = true;
					if (operand.Reg != inst[inst.FindTiedOperand(i)].Reg)
						areTiesRewritten = false;
				}
			}
		}
		let name = func.mSource.Name;
		bool Set(MachineFunctionProperties property, bool? given, bool computed)
		{
			func.SetProperty(property, given ?? computed);
			return !(given.HasValue && given.Value && !computed);
		}
		if (!Set(.NoPHIs, text.mNoPHIs, !hasPHI))
			return Fail(scope $"{name} has explicit property NoPhi, but contains at least one PHI");
		if (hasTies && areTiesRewritten)
			func.SetProperty(.TiedOpsRewritten);
		if (!Set(.IsSSA, text.mIsSSA, IsSSA(func.mRegInfo)))
			return Fail(scope $"{name} has explicit property IsSSA, but is not valid SSA");
		if (!Set(.NoVRegs, text.mNoVRegs, func.mRegInfo.NumVirtual == 0))
			return Fail(scope $"{name} has explicit property NoVRegs, but contains virtual registers");
		if (text.mHasFakeUses.HasValue && !text.mHasFakeUses.Value && hasFakeUses)
			return Fail(scope $"{name} has explicit property hasFakeUses=false, but contains fake uses");
		func.mHasFakeUses = text.mHasFakeUses ?? hasFakeUses;
		return true;
	}

	/// Finds a call by the place of its block and its place among all instructions there. Null after an error.
	MachineInstr FindCall(MachineFunction func, uint64 blockNumber, uint64 offset, StringView what)
	{
		let name = func.mSource.Name;
		if (blockNumber >= (uint64)func.BlockCount)
		{
			Fail(scope $"{name} instruction block out of range. Unable to reference bb:{blockNumber}");
			return null;
		}
		var inst = func.GetBlock((.)blockNumber).mFirst;
		for (uint64 i = 0; (i < offset) && (inst != null); i++)
			inst = inst.mNext;
		if (inst == null)
			Fail(scope $"{name} instruction offset out of range. Unable to reference instruction at bb: {blockNumber} at offset:{offset}");
		else if (!inst.mDesc.IsCall)
		{
			Fail(scope $"{name} {what} should reference call instruction. Instruction at bb:{blockNumber} at offset:{offset} is not a call instruction");
			return null;
		}
		return inst;
	}

	bool ParseCalls(MIParser parser, MIRFunctionText text)
	{
		let func = parser.mFunc;
		for (let entry in text.mCallSites)
		{
			let call = FindCall(func, entry.mBlock, entry.mOffset, "call site info");
			if (call == null)
				return false;
			let site = scope CallSiteInfo();
			for (let pair in entry.mArgRegs)
			{
				if (!parser.ParseNamedRegisterAlone(pair.mRegister.mText, let register))
					return Fail(parser, pair.mRegister);
				site.mArgRegs.Add((register, (.)pair.mArgument));
			}
			if (!mWithCallSites || func.mCallSites.ContainsKey(call))
				continue;
			let kept = new CallSiteInfo();
			kept.mArgRegs.AddRange(site.mArgRegs);
			kept.mCalleeTypeIDs.AddRange(entry.mCalleeTypeIDs);
			func.mCallSites[call] = kept;
		}
		if (!text.mCallSites.IsEmpty && !mWithCallSites)
			return Fail("call site info provided but not used");
		for (let entry in text.mCalledGlobals)
		{
			let call = FindCall(func, entry.mBlock, entry.mOffset, "called global");
			if (call == null)
				return false;
			let callee = func.mSource.mModule.GetNamed(entry.mCallee.mText);
			if (callee == null)
				return Fail(entry.mCallee.mPos, scope $"use of undefined global '{entry.mCallee.mText}'");
			func.mCalledGlobals.Add((call, callee, (.)entry.mFlags));
		}
		return true;
	}
}
