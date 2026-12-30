// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Bitcode/Writer/BitcodeWriter.cpp: constants, instructions and function blocks
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.ADT;
using BeefLLVM.Bitstream;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Bitcode;

extension BitcodeWriter
{
	void AddValue(Value value) => mRecord.Add((uint64)mValues.GetValueId(value));

	static uint32 EncodeFlags(Opcode opcode, InstFlags flags, bool isFloat)
	{
		uint32 Bit(InstFlags flag, int bit) => flags.HasFlag(flag) ? (uint32)1 << bit : 0;
		// nuw and nsw, in that order, for trunc as well.
		if (opcode.CanWrap)
			return Bit(.NUW, 0) | Bit(.NSW, 1);
		if (opcode.CanBeExact)
			return Bit(.Exact, 0);
		if (opcode == .Or)
			return Bit(.Disjoint, 0);
		if (opcode == .GetElementPtr)
			return Bit(.InBounds, 0) | Bit(.NUSW, 1) | Bit(.NUW, 2);
		if (opcode == .ICmp)
			return Bit(.SameSign, 0);
		if (!isFloat)
			return opcode.CanBeNonNeg ? Bit(.NonNeg, 0) : 0;
		uint32 result = 0;
		for (int i < BitcodeEncoding.cFastMath.Count)
		{
			if (((uint32)flags & ((uint32)InstFlags.Reassoc << i)) != 0)
				result |= BitcodeEncoding.cFastMath[i];
		}
		return result;
	}

	void WriteConstants(int first, int end, bool isGlobal)
	{
		if (first == end)
			return;
		mStream.EnterBlock(BlockId.cConstants, 4);
		int aggregateAbbrev = 0, string8Abbrev = 0, string7Abbrev = 0, string6Abbrev = 0;
		if (isGlobal)
		{
			aggregateAbbrev = mStream.AddAbbrev(new .(.Literal(ConstantCode.cAggregate), .Array, .Fixed((uint64)ValueEnumerator.Log2Ceil((uint64)end + 1))));
			string8Abbrev = mStream.AddAbbrev(new .(.Literal(ConstantCode.cString), .Array, .Fixed(8)));
			string7Abbrev = mStream.AddAbbrev(new .(.Literal(ConstantCode.cCstring), .Array, .Fixed(7)));
			string6Abbrev = mStream.AddAbbrev(new .(.Literal(ConstantCode.cCstring), .Array, .Char6));
		}
		IRType currentType = null;
		for (int index = first; index < end; index++)
		{
			let value = mValues.mValues[index].mValue;
			if (value.mType != currentType)
			{
				currentType = value.mType;
				AddType(currentType);
				Emit(ConstantCode.cSettype, cSetTypeAbbrev);
			}
			if (let inlineAsm = value as InlineAsm)
			{
				AddType(inlineAsm.mFunctionType);
				mRecord.Add((inlineAsm.mSideEffect ? 1 : 0) | (inlineAsm.mAlignStack ? 2 : 0) | (inlineAsm.mIntelDialect ? 4 : 0) | (inlineAsm.mCanThrow ? 8 : 0));
				for (let text in String[?](inlineAsm.mAsm, inlineAsm.mConstraints))
				{
					mRecord.Add((uint64)text.Length);
					AddChars(text);
				}
				Emit(ConstantCode.cInlineasm);
				continue;
			}
			let constant = (Constant)value;
			if (constant.IsNullValue)
				Emit(ConstantCode.cNull);
			else if (constant is PoisonValue)
				Emit(ConstantCode.cPoison);
			else if (constant is UndefValue)
				Emit(ConstantCode.cUndef);
			else if (let number = constant as ConstantInt)
			{
				let isWide = number.mValue.Width > 64;
				if (isWide)
					AddWords(number.mValue);
				else
					mRecord.Add(BitcodeEncoding.Signed((uint64)number.SExtValue));
				Emit(isWide ? ConstantCode.cWideInteger : ConstantCode.cInteger, isWide ? 0 : cIntegerAbbrev);
			}
			else if (let number = constant as ConstantFP)
			{
				let bits = number.mValue.mBits;
				if (currentType.mKind == .X86FP80)
				{
					mRecord.Add((bits.GetWord(1) << 48) | (bits.GetWord(0) >> 16));
					mRecord.Add(bits.GetWord(0) & 0xFFFF);
				}
				else
				{
					for (int i < bits.WordCount)
						mRecord.Add(bits.GetWord(i));
				}
				Emit(ConstantCode.cFloat);
			}
			else if (let string = constant as ConstantString)
			{
				let bytes = StringView(string.mBytes);
				if (bytes.IndexOf('\0') != bytes.Length - 1)
				{
					AddBytes(bytes);
					Emit(ConstantCode.cString, string8Abbrev);
					continue;
				}
				let text = bytes.Substring(0, bytes.Length - 1);
				let encoding = GetEncoding(text);
				AddBytes(text);
				Emit(ConstantCode.cCstring, (encoding == .Char6) ? string6Abbrev : (encoding == .SevenBits) ? string7Abbrev : 0);
			}
			else if (ValueEnumerator.IsDataSequence(constant))
			{
				for (int i < constant.NumOperands)
				{
					let element = constant.GetOperand(i);
					mRecord.Add((element is ConstantInt) ? ((ConstantInt)element).ZExtValue : ((ConstantFP)element).mValue.mBits.ZExtValue);
				}
				Emit(ConstantCode.cData);
			}
			else if (constant is ConstantAggregate)
			{
				for (int i < constant.NumOperands)
					AddValue(mValues.Lower(constant.GetOperand(i)));
				Emit(ConstantCode.cAggregate, aggregateAbbrev);
			}
			else if (let expr = constant as ConstantExpr)
				WriteExpression(expr);
			else if (let address = constant as BlockAddress)
			{
				AddTypeAndValue(address.Func);
				mRecord.Add((uint64)mValues.GetGlobalBlockId(address.Block));
				Emit(ConstantCode.cBlockaddress);
			}
			else if (let wrapper = constant as GlobalWrapper)
			{
				AddTypeAndValue(wrapper.GetOperand(0));
				Emit((wrapper.mKind == .NoCFI) ? ConstantCode.cNoCfiValue : ConstantCode.cDsoLocalEquivalent);
			}
			else if (constant is ConstantPtrAuth)
			{
				for (int i < constant.NumOperands)
					AddValue(constant.GetOperand(i));
				Emit(ConstantCode.cPtrauth2);
			}
			else
				Runtime.FatalError("unknown constant");
		}
		mStream.ExitBlock();
	}

	void AddTypeAndValue(Value value)
	{
		AddType(value.mType);
		AddValue(value);
	}

	void WriteExpression(ConstantExpr expr)
	{
		let operands = scope List<Value>();
		for (int i < expr.NumOperands)
			operands.Add(mValues.Lower(expr.GetOperand(i)));
		let flags = EncodeFlags(expr.mOpcode, expr.mFlags, false);
		switch (expr.mOpcode)
		{
		case .GetElementPtr:
			AddType(expr.mSourceType);
			mRecord.Add(flags);
			if (expr.mHasInRange)
				AddRange(expr.mInRangeLow, expr.mInRangeHigh, true);
			for (let operand in operands)
				AddTypeAndValue(operand);
			Emit(expr.mHasInRange ? ConstantCode.cCeGepWithInrange : ConstantCode.cCeGep);
		case .ExtractElement:
			AddTypeAndValue(operands[0]);
			AddTypeAndValue(operands[1]);
			Emit(ConstantCode.cCeExtractelt);
		case .InsertElement:
			AddValue(operands[0]);
			AddValue(operands[1]);
			AddTypeAndValue(operands[2]);
			Emit(ConstantCode.cCeInsertelt);
		case .ShuffleVector:
			let isSameType = expr.mType == operands[0].mType;
			if (!isSameType)
				AddType(operands[0].mType);
			AddValue(operands[0]);
			AddValue(operands[1]);
			AddValue(mValues.GetMask(expr.mType, expr.mMask));
			Emit(isSameType ? ConstantCode.cCeShufflevec : ConstantCode.cCeShufvecEx);
		default:
			if (expr.mOpcode.IsCast)
			{
				mRecord.Add(BitcodeEncoding.cCasts[(int)expr.mOpcode - (int)Opcode.Trunc]);
				AddTypeAndValue(operands[0]);
				Emit(ConstantCode.cCeCast, cCastExprAbbrev);
				return;
			}
			mRecord.Add(BitcodeEncoding.cBinaryOps[(int)expr.mOpcode - (int)Opcode.Add]);
			AddValue(operands[0]);
			AddValue(operands[1]);
			if (flags != 0)
				mRecord.Add(flags);
			Emit(ConstantCode.cCeBinop);
		}
	}

	// Instructions

	/// Number the next instruction with a result gets.
	int mNextId;

	/// Relative to the current instruction, in 32 bits. Forward references wrap around.
	void PushValue(Value value) => mRecord.Add((uint32)(int32)(mNextId - mValues.GetValueId(mValues.Lower(value))));

	/// Adds the type of a forward reference and returns true for one.
	bool PushValueAndType(Value value)
	{
		PushValue(value);
		if (mValues.GetValueId(mValues.Lower(value)) < mNextId)
			return false;
		AddType(value.mType);
		return true;
	}

	void PushArguments(CallBase call)
	{
		let numParams = call.mFunctionType.NumParams;
		for (int i < call.mNumArgs)
		{
			if (i < numParams)
				PushValue(call.GetOperand(i));
			else
				PushValueAndType(call.GetOperand(i));
		}
	}

	void WriteBundles(CallBase call)
	{
		if (call.mBundles == null)
			return;
		for (let bundle in call.mBundles)
		{
			mRecord.Add((uint64)mBundleTags.IndexOf(bundle.mTag));
			for (int i < bundle.mCount)
			{
				let input = call.GetOperand(bundle.mBegin + i);
				if (input is MetadataAsValue)
				{
					// Marks that the number is one of metadata.
					mRecord.Add(0x80000000);
					PushValue(input);
				}
				else
					PushValueAndType(input);
			}
			Emit(FunctionCode.cOperandBundle);
		}
	}

	void PushScope(MemoryInst inst) => mRecord.Add((inst.mSyncScope == null) ? BitcodeEncoding.cSystemScope : (uint64)mSyncScopes.IndexOf(inst.mSyncScope));

	void WriteInstruction(Instruction inst)
	{
		mValues.SetInstructionId(inst);
		let flags = EncodeFlags(inst.mOpcode, inst.mFlags, inst.IsFPMathOperator);
		void PushFlags()
		{
			if (flags != 0)
				mRecord.Add(flags);
		}
		// The abbreviations with flags follow the ones without.
		int WithFlags(bool isForward, int abbrev) => isForward ? 0 : (flags != 0) ? abbrev + 1 : abbrev;

		switch (inst.mOpcode)
		{
		case .FNeg:
			let isForward = PushValueAndType(inst.GetOperand(0));
			mRecord.Add(0);
			PushFlags();
			Emit(FunctionCode.cInstUnop, WithFlags(isForward, cUnopAbbrev));
		case .GetElementPtr:
			mRecord.Add(flags);
			AddType(((GetElementPtrInst)inst).mSourceType);
			for (int i < inst.NumOperands)
				PushValueAndType(inst.GetOperand(i));
			Emit(FunctionCode.cInstGep, cGepAbbrev);
		case .ExtractValue, .InsertValue:
			for (int i < inst.NumOperands)
				PushValueAndType(inst.GetOperand(i));
			for (let index in ((ValueIndexInst)inst).mIndices)
				mRecord.Add(index);
			Emit((inst.mOpcode == .ExtractValue) ? FunctionCode.cInstExtractval : FunctionCode.cInstInsertval);
		case .Select:
			PushValueAndType(inst.GetOperand(1));
			PushValue(inst.GetOperand(2));
			PushValueAndType(inst.GetOperand(0));
			PushFlags();
			Emit(FunctionCode.cInstVselect);
		case .ExtractElement:
			PushValueAndType(inst.GetOperand(0));
			PushValueAndType(inst.GetOperand(1));
			Emit(FunctionCode.cInstExtractelt);
		case .InsertElement:
			PushValueAndType(inst.GetOperand(0));
			PushValue(inst.GetOperand(1));
			PushValueAndType(inst.GetOperand(2));
			Emit(FunctionCode.cInstInsertelt);
		case .ShuffleVector:
			PushValueAndType(inst.GetOperand(0));
			PushValue(inst.GetOperand(1));
			PushValue(mValues.GetMask(inst.mType, ((ShuffleVectorInst)inst).mMask));
			Emit(FunctionCode.cInstShufflevec);
		case .ICmp, .FCmp:
			let isForward = PushValueAndType(inst.GetOperand(0));
			PushValue(inst.GetOperand(1));
			let predicate = ((CmpInst)inst).mPredicate;
			mRecord.Add(predicate.IsInt ? (uint64)predicate - (uint64)CmpPredicate.IEQ + 32 : (uint64)predicate);
			PushFlags();
			Emit(FunctionCode.cInstCmp2, WithFlags(isForward, cCmpAbbrev));
		case .Ret:
			if (inst.NumOperands == 0)
			{
				Emit(FunctionCode.cInstRet, cRetVoidAbbrev);
				break;
			}
			let isForward = PushValueAndType(inst.GetOperand(0));
			Emit(FunctionCode.cInstRet, isForward ? 0 : cRetValueAbbrev);
		case .Br:
			if (inst.NumOperands == 1)
			{
				AddValue(inst.GetOperand(0));
				Emit(FunctionCode.cInstBr, cBrAbbrev);
				break;
			}
			AddValue(inst.GetOperand(1));
			AddValue(inst.GetOperand(2));
			PushValue(inst.GetOperand(0));
			Emit(FunctionCode.cInstBr, cCondBrAbbrev);
		case .Switch, .IndirectBr:
			AddType(inst.GetOperand(0).mType);
			PushValue(inst.GetOperand(0));
			for (int i = 1; i < inst.NumOperands; i++)
				AddValue(inst.GetOperand(i));
			Emit((inst.mOpcode == .Switch) ? FunctionCode.cInstSwitch : FunctionCode.cInstIndirectbr);
		case .Invoke, .CallBr:
			let call = (CallBase)inst;
			WriteBundles(call);
			mRecord.Add((uint64)mValues.GetAttributeListId(call.mAttributes));
			let isInvoke = inst.mOpcode == .Invoke;
			mRecord.Add(isInvoke ? call.mCallingConv | (1 << 13) : (call.mCallingConv << 1) | (1 << 15));
			AddValue(inst.GetSuccessor(0));
			let numSuccessors = inst.NumSuccessors;
			if (!isInvoke)
				mRecord.Add((uint64)numSuccessors - 1);
			for (int i = 1; i < numSuccessors; i++)
				AddValue(inst.GetSuccessor(i));
			AddType(call.mFunctionType);
			PushValueAndType(call.Callee);
			PushArguments(call);
			Emit(isInvoke ? FunctionCode.cInstInvoke : FunctionCode.cInstCallbr);
		case .Resume, .Freeze:
			PushValueAndType(inst.GetOperand(0));
			Emit((inst.mOpcode == .Resume) ? FunctionCode.cInstResume : FunctionCode.cInstFreeze);
		case .CleanupRet, .CatchRet:
			PushValue(inst.GetOperand(0));
			if (inst.NumOperands > 1)
				AddValue(inst.GetOperand(1));
			Emit((inst.mOpcode == .CleanupRet) ? FunctionCode.cInstCleanupret : FunctionCode.cInstCatchret);
		case .CleanupPad, .CatchPad:
			PushValue(inst.GetOperand(0));
			mRecord.Add((uint64)inst.NumOperands - 1);
			for (int i = 1; i < inst.NumOperands; i++)
				PushValueAndType(inst.GetOperand(i));
			Emit((inst.mOpcode == .CleanupPad) ? FunctionCode.cInstCleanuppad : FunctionCode.cInstCatchpad);
		case .CatchSwitch:
			PushValue(inst.GetOperand(0));
			mRecord.Add((uint64)((CatchSwitchInst)inst).NumHandlers);
			for (int i = 1; i < inst.NumOperands; i++)
				AddValue(inst.GetOperand(i));
			Emit(FunctionCode.cInstCatchswitch);
		case .Unreachable: Emit(FunctionCode.cInstUnreachable, cUnreachableAbbrev);
		case .PHI:
			// Forward references are common here, so these are signed.
			let phi = (PHINode)inst;
			AddType(inst.mType);
			for (int i < phi.NumIncoming)
			{
				mRecord.Add(BitcodeEncoding.Signed((uint64)(int64)(mNextId - mValues.GetValueId(mValues.Lower(phi.GetIncomingValue(i))))));
				AddValue(phi.GetIncomingBlock(i));
			}
			PushFlags();
			Emit(FunctionCode.cInstPhi);
		case .LandingPad:
			AddType(inst.mType);
			AddFlag(((LandingPadInst)inst).mCleanup);
			mRecord.Add((uint64)inst.NumOperands);
			for (int i < inst.NumOperands)
			{
				AddFlag(inst.GetOperand(i).mType.IsArray);
				PushValueAndType(inst.GetOperand(i));
			}
			Emit(FunctionCode.cInstLandingpad);
		case .Alloca:
			let alloca = (AllocaInst)inst;
			AddType(alloca.mAllocatedType);
			AddTypeAndValue(inst.GetOperand(0));
			let align = BitcodeEncoding.Align(alloca.mAlign);
			mRecord.Add((align & 31) | (alloca.mInAlloca ? 1 << 5 : 0) | (1 << 6) | (alloca.mSwiftError ? 1 << 7 : 0) | ((align >> 5) << 8));
			if (inst.mType.AddressSpace != mModule.mDataLayout.mAllocaAddressSpace)
				mRecord.Add((uint64)inst.mType.AddressSpace);
			Emit(FunctionCode.cInstAlloca);
		case .Load, .Store:
			let memory = (MemoryInst)inst;
			let isLoad = inst.mOpcode == .Load;
			bool isForward = PushValueAndType(memory.Pointer);
			if (isLoad)
				AddType(inst.mType);
			else
				isForward |= PushValueAndType(inst.GetOperand(0));
			mRecord.Add(BitcodeEncoding.Align(memory.mAlign));
			AddFlag(inst.IsVolatile);
			if (memory.IsAtomic)
			{
				mRecord.Add((uint64)memory.mOrdering);
				PushScope(memory);
				Emit(isLoad ? FunctionCode.cInstLoadatomic : FunctionCode.cInstStoreatomic);
				break;
			}
			Emit(isLoad ? FunctionCode.cInstLoad : FunctionCode.cInstStore, isForward ? 0 : isLoad ? cLoadAbbrev : cStoreAbbrev);
		case .AtomicCmpXchg:
			let memory = (MemoryInst)inst;
			PushValueAndType(inst.GetOperand(0));
			PushValueAndType(inst.GetOperand(1));
			PushValue(inst.GetOperand(2));
			AddFlag(inst.IsVolatile);
			mRecord.Add((uint64)memory.mOrdering);
			PushScope(memory);
			mRecord.Add((uint64)memory.mFailureOrdering);
			AddFlag(memory.mWeak);
			mRecord.Add(BitcodeEncoding.Align(memory.mAlign));
			Emit(FunctionCode.cInstCmpxchg);
		case .AtomicRMW:
			let memory = (MemoryInst)inst;
			PushValueAndType(inst.GetOperand(0));
			PushValueAndType(inst.GetOperand(1));
			mRecord.Add(BitcodeEncoding.cRMWOperations[(int)memory.mOperation]);
			AddFlag(inst.IsVolatile);
			mRecord.Add((uint64)memory.mOrdering);
			PushScope(memory);
			mRecord.Add(BitcodeEncoding.Align(memory.mAlign));
			Emit(FunctionCode.cInstAtomicrmw);
		case .Fence:
			mRecord.Add((uint64)((MemoryInst)inst).mOrdering);
			PushScope((MemoryInst)inst);
			Emit(FunctionCode.cInstFence);
		case .Call:
			let call = (CallBase)inst;
			WriteBundles(call);
			mRecord.Add((uint64)mValues.GetAttributeListId(call.mAttributes));
			let kind = call.mTailKind;
			mRecord.Add((call.mCallingConv << 1) | (((kind == .Tail) || (kind == .MustTail)) ? 1 : 0) | ((kind == .MustTail) ? 1 << 14 : 0) | (1 << 15) |
				((kind == .NoTail) ? 1 << 16 : 0) | ((flags != 0) ? 1 << 17 : 0));
			PushFlags();
			AddType(call.mFunctionType);
			PushValueAndType(call.Callee);
			PushArguments(call);
			Emit(FunctionCode.cInstCall);
		case .VAArg:
			AddType(inst.GetOperand(0).mType);
			PushValue(inst.GetOperand(0));
			AddType(inst.mType);
			Emit(FunctionCode.cInstVaarg);
		default:
			let isForward = PushValueAndType(inst.GetOperand(0));
			if (inst.mOpcode.IsCast)
			{
				AddType(inst.mType);
				mRecord.Add(BitcodeEncoding.cCasts[(int)inst.mOpcode - (int)Opcode.Trunc]);
				PushFlags();
				Emit(FunctionCode.cInstCast, WithFlags(isForward, cCastAbbrev));
				break;
			}
			PushValue(inst.GetOperand(1));
			mRecord.Add(BitcodeEncoding.cBinaryOps[(int)inst.mOpcode - (int)Opcode.Add]);
			PushFlags();
			Emit(FunctionCode.cInstBinop, WithFlags(isForward, cBinopAbbrev));
		}
	}

	void WriteFunction(IRFunction func)
	{
		mFunctionPositions[func] = mStream.Position;
		mStream.EnterBlock(BlockId.cFunction, 5);
		mValues.IncorporateFunction(func);
		mRecord.Add((uint64)mValues.mBlocks.Count);
		Emit(FunctionCode.cDeclareblocks);
		WriteConstants(mValues.mFirstConstant, mValues.mFirstInstruction, false);
		WriteFunctionMetadata();

		mNextId = mValues.mFirstInstruction;
		bool hasAttachments = (func.mMetadata != null) && !func.mMetadata.IsEmpty;
		MDNode lastLocation = null;
		let addressUsers = scope List<IRFunction>();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				WriteInstruction(inst);
				if (!inst.mType.IsVoid)
					mNextId++;
				if (inst.mMetadata != null)
				{
					for (let attachment in inst.mMetadata)
						hasAttachments |= attachment.mKind != (int)MDKind.Dbg;
				}
				let location = inst.GetMetadata((int)MDKind.Dbg);
				if (location != null)
				{
					if (location == lastLocation)
						Emit(FunctionCode.cDebugLocAgain);
					else
						WriteDebugLocation(location);
					lastLocation = location;
				}
				if (inst.mDbgRecords != null)
				{
					for (let record in inst.mDbgRecords)
						WriteDebugRecord(record);
				}
			}
			AddAddressUsers(block, addressUsers);
		}
		if (!addressUsers.IsEmpty)
		{
			for (let user in addressUsers)
				AddValue(user);
			Emit(FunctionCode.cBlockaddrUsers);
		}
		WriteFunctionSymbols(func);
		if (hasAttachments)
			WriteAttachments(func);
		WriteUseLists(func);
		mValues.PurgeFunction();
		mStream.ExitBlock();
	}

	/// The other functions that use the block's address, directly or through constants. They have to be read together with this one.
	static void AddAddressUsers(BasicBlock block, List<IRFunction> functions)
	{
		let worklist = scope List<Value>();
		let visited = scope HashSet<Value>();
		for (let use in block.Uses)
		{
			if (use.mUser is BlockAddress)
				worklist.Add(use.mUser);
		}
		while (!worklist.IsEmpty)
		{
			for (let use in worklist.PopBack().Uses)
			{
				if (let inst = use.mUser as Instruction)
				{
					let func = inst.Func;
					if ((func != block.mFunc) && (func != null) && !functions.Contains(func))
						functions.Add(func);
				}
				else if ((use.mUser is Constant) && !(use.mUser is GlobalValue) && visited.Add(use.mUser))
					worklist.Add(use.mUser);
			}
		}
	}

	void WriteFunctionSymbols(IRFunction func)
	{
		let names = scope StringMapOrder();
		let values = scope List<Value>();
		for (let value in func.mSymbols.Values)
		{
			names.Add(value.mName);
			values.Add(value);
		}
		if (values.IsEmpty)
			return;
		mStream.EnterBlock(BlockId.cValueSymtab, 4);
		let order = scope List<int>();
		names.GetOrder(order);
		for (let index in order)
		{
			let value = values[index];
			AddValue(value);
			AddBytes(value.mName);
			let encoding = GetEncoding(value.mName);
			let isBlock = value is BasicBlock;
			int abbrev = cEntry8Abbrev;
			if (encoding == .Char6)
				abbrev = isBlock ? cBlockEntry6Abbrev : cEntry6Abbrev;
			else if (!isBlock && (encoding == .SevenBits))
				abbrev = cEntry7Abbrev;
			Emit(isBlock ? SymtabCode.cBbentry : SymtabCode.cEntry, abbrev);
		}
		mStream.ExitBlock();
	}
}
