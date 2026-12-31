// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of BitcodeReader::parseFunctionBody, BitcodeReader::parseValueSymbolTable and BitcodeReader::materialize in
// llvm/lib/Bitcode/Reader/BitcodeReader.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Bitstream;
using BeefLLVM.IR;
using BeefLLVM.Support;

namespace BeefLLVM.Bitcode;

extension BitcodeReader
{
	IRFunction mFunc;
	/// The blocks of mFunc.
	List<BasicBlock> mBlocks;
	/// The block being filled; null after the last terminator.
	BasicBlock mBlock;
	int mBlockIndex;
	Instruction mLast;
	/// Those without a result included.
	List<Instruction> mInstructions = new .() ~ delete _;
	/// Stand-ins for values that were referred to but not defined yet.
	Dictionary<uint64, Argument> mForward = new .() ~ delete _;
	/// The location DEBUG_LOC_AGAIN repeats.
	MDNode mLocation;
	bool mSeenDebugIntrinsic, mSeenDebugRecord;
	/// Properties of loops had other names in the files that have one record for each string.
	bool mSeenOldLoopTag;

	class Bundle
	{
		public String mTag;
		public List<Value> mInputs = new .() ~ delete _;
	}
	/// For the next call.
	List<Bundle> mBundles = new .() ~ DeleteContainerAndItems!(_);

	static Opcode? DecodeBinaryOp(uint64 code, IRType type)
	{
		let isFloat = type.IsFPOrFPVector;
		if (!isFloat && !type.IsIntOrIntVector)
			return null;
		for (int i < BitcodeEncoding.cBinaryOps.Count)
		{
			let opcode = (Opcode)((int)Opcode.Add + i);
			if ((BitcodeEncoding.cBinaryOps[i] == code) && (opcode.IsFloatBinaryOp == isFloat))
				return opcode;
		}
		return null;
	}

	static Opcode? DecodeCast(uint64 code)
	{
		let index = BitcodeEncoding.IndexOf(BitcodeEncoding.cCasts, code);
		return (index < 0) ? null : (Opcode)((int)Opcode.Trunc + index);
	}

	static InstFlags DecodeFlags(Opcode opcode, uint64 bits, bool isFloat)
	{
		InstFlags Flag(int bit, InstFlags flag) => (((bits >> bit) & 1) != 0) ? flag : .None;
		if (opcode.CanWrap)
			return Flag(0, .NUW) | Flag(1, .NSW);
		if (opcode.CanBeExact)
			return Flag(0, .Exact);
		if (opcode == .Or)
			return Flag(0, .Disjoint);
		if (opcode == .GetElementPtr)
			return Flag(0, .InBounds | .NUSW) | Flag(1, .NUSW) | Flag(2, .NUW);
		if (opcode == .ICmp)
			return Flag(0, .SameSign);
		if (!isFloat)
			return opcode.CanBeNonNeg ? Flag(0, .NonNeg) : .None;
		// Once a flag of its own that meant all of them.
		if ((bits & 1) != 0)
			return .FastMath;
		InstFlags result = .None;
		for (int i < BitcodeEncoding.cFastMath.Count)
		{
			if ((bits & BitcodeEncoding.cFastMath[i]) != 0)
				result |= (InstFlags)((uint32)InstFlags.Reassoc << i);
		}
		return result;
	}

	// Values

	/// The next number is defined.
	void Define(Value value)
	{
		let id = (uint64)mValues.Count;
		mValues.Add(value);
		if (!(mForward.GetAndRemove(id) case .Ok(let entry)))
			return;
		let standIn = entry.value;
		if (standIn.mType != value.mType)
		{
			mContext.Own(standIn);
			Fail("Assigned value does not match type of forward declaration");
			return;
		}
		standIn.ReplaceAllUsesWith(value);
		delete standIn;
	}

	/// The value with a number, which may only be defined later. The type is null when it is not known, and must match otherwise.
	Value GetValue(uint64 id, IRType type)
	{
		if (id < (uint64)mValues.Count)
		{
			let value = mValues[(int)id];
			if ((value != null) && ((type == null) || (value.mType == type)))
				return value;
			Fail("Invalid value");
			return null;
		}
		if ((mFunc == null) || (type == null) || !type.IsFirstClass || type.IsLabel || type.IsMetadata || (id > uint32.MaxValue))
		{
			Fail("Invalid value");
			return null;
		}
		if (mForward.TryGetValue(id, let known))
		{
			if (known.mType == type)
				return known;
			Fail("Invalid value");
			return null;
		}
		let standIn = new Argument(type, null, 0);
		mForward[id] = standIn;
		return standIn;
	}

	Value GetMetadataOperand(uint64 id)
	{
		let metadata = GetMetadata(id);
		if (Failed)
			return null;
		// Nodes may still be merged with equal ones, so their wrappers are not shared yet.
		if (metadata is MDNode)
			return mContext.Own(new MetadataAsValue(mContext.MetadataType, metadata));
		return mContext.GetMetadataValue(metadata);
	}

	/// Numbers in instructions count back from the next value to be defined, in 32 bits.
	uint64 TakeId() => (uint32)mValues.Count &- (uint32)Take();

	/// An operand whose type follows from the others.
	Value TakeValue(IRType type)
	{
		let id = TakeId();
		if (Failed)
			return null;
		return type.IsMetadata ? GetMetadataOperand(id) : GetValue(id, type);
	}

	/// An operand that brings its type along when it is not defined yet.
	Value TakeTypedValue()
	{
		let id = TakeId();
		if (Failed)
			return null;
		if (id < (uint64)mValues.Count)
			return GetValue(id, null);
		let type = TakeType();
		if (Failed)
			return null;
		return type.IsMetadata ? GetMetadataOperand(id) : GetValue(id, type);
	}

	BasicBlock TakeBlock()
	{
		let id = Take();
		if (id < (uint64)mBlocks.Count)
			return mBlocks[(int)id];
		Fail("Invalid record");
		return null;
	}

	AtomicOrdering TakeOrdering()
	{
		let code = Take();
		return (code <= (uint64)AtomicOrdering.SequentiallyConsistent) ? (.)code : .SequentiallyConsistent;
	}

	/// Null for the system scope, which is also used for unknown ones.
	String TakeScope()
	{
		let id = Take();
		if (mSyncScopes.IsEmpty)
			return (id == 0) ? new .(BitcodeEncoding.cSyncScopes[0]) : null;
		if ((id >= (uint64)mSyncScopes.Count) || mSyncScopes[(int)id].IsEmpty)
			return null;
		return new .(mSyncScopes[(int)id]);
	}

	// Function blocks

	void ReadFunction(IRFunction func)
	{
		mStream.EnterBlock(BlockId.cFunction);
		let numValues = mValues.Count;
		let numMetadata = mMetadata.Count;
		mFunc = func;
		mBlocks = null;
		mBlock = null;
		mBlockIndex = 0;
		mLast = null;
		mLocation = null;
		mInstructions.Clear();
		for (let arg in func.mArgs)
			mValues.Add(arg);

		loop: while (true)
		{
			mRecord.Clear();
			mNext = 0;
			switch (mStream.Advance())
			{
			case .Error: return;
			case .EndBlock: break loop;
			case .SubBlock(let id):
				switch (id)
				{
				case BlockId.cConstants: ReadConstants();
				case BlockId.cValueSymtab: ReadSymbols();
				case BlockId.cMetadataAttachment: ReadAttachments();
				case BlockId.cMetadata: ReadMetadata();
				case BlockId.cUselist:
					if (mBlocks == null)
						Fail("Invalid record");
					else
						ReadUseLists();
				default: mStream.SkipBlock();
				}
			case .Record(let abbrev):
				let code = mStream.ReadRecord(abbrev, mRecord);
				if (!Failed)
					ReadFunctionRecord(code);
			}
		}

		if (!mBundles.IsEmpty)
			Fail("Operand bundles found with no consumer");
		if (!mForward.IsEmpty)
			Fail("Never resolved value found in function");
		if ((mBlocks == null) || (mBlock != null))
			Fail("Function ends before its last block does");
		mFunc = null;
		mValues.Count = numValues;
		mMetadata.Count = numMetadata;
	}

	void DeclareBlocks()
	{
		let count = Take();
		if (mBlocks != null)
			Fail("Invalid multiple blocks");
		else if ((count == 0) || (count > (uint64)mStream.BitCount))
			Fail("Invalid record");
		if (Failed)
			return;
		if (!mFunctionBlocks.TryGetValue(mFunc, out mBlocks))
		{
			mBlocks = new .();
			mFunctionBlocks[mFunc] = mBlocks;
		}
		if ((uint64)mBlocks.Count > count)
		{
			Fail("Invalid ID");
			return;
		}
		for (uint64 i < count)
		{
			if (i == (uint64)mBlocks.Count)
				mBlocks.Add(null);
			if (mBlocks[(int)i] == null)
				mBlocks[(int)i] = new .(mContext);
			mFunc.Insert(mBlocks[(int)i]);
		}
		mBlock = mBlocks[0];
	}

	/// Appends an instruction to the current block. It may be null after an error.
	void Insert(Instruction inst)
	{
		if (inst == null)
		{
			Fail("Invalid record");
			return;
		}
		mBlock.Insert(inst);
		mInstructions.Add(inst);
		mLast = inst;
		if (inst.IsTerminator)
			mBlock = (++mBlockIndex < mBlocks.Count) ? mBlocks[mBlockIndex] : null;
		if (!inst.mType.IsVoid)
			Define(inst);
	}

	void ReadFunctionRecord(uint32 code)
	{
		switch (code)
		{
		case FunctionCode.cDeclareblocks: DeclareBlocks();
		// Only of use to readers that load functions one by one.
		case FunctionCode.cBlockaddrUsers:
		case FunctionCode.cDebugLoc:
			mLocation = ReadLocation();
			SetLocation();
		case FunctionCode.cDebugLocAgain: SetLocation();
		case FunctionCode.cOperandBundle:
			let tag = Take();
			if (tag >= (uint64)mBundleTags.Count)
			{
				Fail("Invalid record");
				return;
			}
			let bundle = new Bundle();
			mBundles.Add(bundle);
			bundle.mTag = mBundleTags[(int)tag];
			while (HasMore && !Failed)
			{
				// Marks that the next number is one of metadata.
				if (mRecord[mNext] == 0x80000000)
				{
					mNext++;
					bundle.mInputs.Add(TakeValue(mContext.MetadataType));
				}
				else
					bundle.mInputs.Add(TakeTypedValue());
			}
		case FunctionCode.cDebugRecordValue, FunctionCode.cDebugRecordValueSimple, FunctionCode.cDebugRecordDeclare,
			FunctionCode.cDebugRecordDeclareValue, FunctionCode.cDebugRecordAssign, FunctionCode.cDebugRecordLabel:
			ReadDebugRecord(code);
		default:
			if (mBlock == null)
			{
				Fail("Invalid instruction with no BB");
				return;
			}
			let inst = ReadInstruction(code);
			if (Failed && (inst != null))
			{
				inst.DropAllReferences();
				delete inst;
				return;
			}
			if (!Failed)
				Insert(inst);
		}
	}

	void SetLocation()
	{
		if ((mLast == null) || (mLocation == null))
			Fail("Invalid record");
		else
			mLast.SetMetadata((.)MDKind.Dbg, mLocation);
	}

	/// The records of a location have no code and no distinct flag, and 32 bits per number.
	MDNode ReadLocation()
	{
		if (mRecord.Count < 4)
		{
			Fail("Invalid record");
			return null;
		}
		if (mRecord[2] == 0)
		{
			Fail("Invalid record");
			return null;
		}
		mRecord[2]--;
		mRecord.Insert(0, 0);
		while (mRecord.Count < 8)
			mRecord.Add(0);
		let node = NewNode("DILocation");
		FillNode(node, MetadataCode.cLocation);
		return node;
	}

	void ReadDebugRecord(uint32 code)
	{
		mSeenDebugRecord = true;
		if (mLast == null)
		{
			Fail("Invalid dbg record: missing instruction");
			return;
		}
		MDNode TakeNode(StringView kind)
		{
			let node = GetMetadata(Take()) as MDNode;
			if (!Failed && ((node == null) || (node.mKind == null) || (node.mKind.mName != kind)))
				Fail("Invalid dbg record: unexpected kind of metadata");
			return node;
		}
		let record = new DbgRecord();
		record.mKind = new .();
		if (mLast.mDbgRecords == null)
			mLast.mDbgRecords = new .();
		mLast.mDbgRecords.Add(record);
		let args = record.mArgs;
		let location = TakeNode("DILocation");
		if (code == FunctionCode.cDebugRecordLabel)
		{
			record.mKind.Set("label");
			args.Add(TakeNode("DILabel"));
			args.Add(location);
			return;
		}
		let variable = TakeNode("DILocalVariable");
		let expression = TakeNode("DIExpression");
		Metadata value;
		if (code == FunctionCode.cDebugRecordValueSimple)
		{
			let simple = TakeTypedValue();
			value = Failed ? null : mContext.GetValueMetadata(simple);
		}
		else
			value = GetMetadata(Take());
		args.Add(value);
		args.Add(variable);
		args.Add(expression);
		switch (code)
		{
		case FunctionCode.cDebugRecordDeclare: record.mKind.Set("declare");
		case FunctionCode.cDebugRecordDeclareValue: record.mKind.Set("declare_value");
		case FunctionCode.cDebugRecordAssign:
			record.mKind.Set("assign");
			args.Add(TakeNode("DIAssignID"));
			let addressExpression = TakeNode("DIExpression");
			args.Add(GetMetadata(Take()));
			args.Add(addressExpression);
		default: record.mKind.Set("value");
		}
		args.Add(location);
	}

	void ReadSymbols()
	{
		mStream.EnterBlock(BlockId.cValueSymtab);
		let name = scope String();
		while (NextRecord(let code))
		{
			if ((code != SymtabCode.cEntry) && (code != SymtabCode.cBbentry))
				continue;
			Value value;
			if (code == SymtabCode.cBbentry)
			{
				if (mBlocks == null)
				{
					Fail("Invalid record");
					return;
				}
				value = TakeBlock();
			}
			else
				value = GetValue(Take(), null);
			if (Failed)
				return;
			if (!(value is BasicBlock) && !(value is Argument) && !(value is Instruction))
			{
				Fail("Invalid value name");
				return;
			}
			name.Clear();
			TakeText(name);
			mFunc.mSymbols.SetName(value, name);
		}
	}

	void ReadAttachments()
	{
		mStream.EnterBlock(BlockId.cMetadataAttachment);
		while (NextRecord(let code))
		{
			if (code != MetadataCode.cAttachment)
				continue;
			if ((mRecord.Count & 1) == 0)
			{
				ReadGlobalAttachment(mFunc);
				continue;
			}
			let id = Take();
			if (id >= (uint64)mInstructions.Count)
			{
				Fail("Invalid ID");
				return;
			}
			while (HasMore && !Failed)
			{
				let kind = TakeMetadataKind();
				let node = GetMetadata(Take()) as MDNode;
				if (Failed)
					return;
				// Upstream drops attachments of metadata on local values too.
				if (node == null)
					Fail("Invalid metadata attachment: expect fwd ref to MDNode");
				else
					mInstructions[(int)id].SetMetadata(kind, node);
			}
		}
	}

	// Instructions

	Instruction ReadInstruction(uint32 code)
	{
		let voidType = mContext.VoidType;
		switch (code)
		{
		case FunctionCode.cInstUnop:
			let value = TakeTypedValue();
			let operation = Take();
			if (Failed || (operation != 0) || !value.mType.IsFPOrFPVector)
				return null;
			return WithFlags(new Instruction(.FNeg, value.mType, value));
		case FunctionCode.cInstBinop:
			let a = TakeTypedValue();
			let b = Failed ? null : TakeValue(a.mType);
			let operation = Take();
			let opcode = Failed ? null : DecodeBinaryOp(operation, a.mType);
			return opcode.HasValue ? WithFlags(new Instruction(opcode.Value, a.mType, a, b)) : null;
		case FunctionCode.cInstCast:
			let value = TakeTypedValue();
			let type = TakeType();
			let opcode = DecodeCast(Take());
			if (!Failed && opcode.HasValue && AutoUpgrade.IsOldBitCast(opcode.Value, value.mType, type))
			{
				let number = new Instruction(.PtrToInt, mContext.Int64Type, value);
				mBlock.Insert(number);
				mInstructions.Add(number);
				return new Instruction(.IntToPtr, type, number);
			}
			if (Failed || !opcode.HasValue || !ConstantFold.CastIsValid(opcode.Value, value.mType, type))
				return null;
			return WithFlags(new Instruction(opcode.Value, type, value));
		case FunctionCode.cInstGep:
			let flags = DecodeFlags(.GetElementPtr, Take(), false);
			let type = TakeType();
			let operands = scope List<Value>();
			while (HasMore && !Failed)
				operands.Add(TakeTypedValue());
			if (Failed || operands.IsEmpty || !CheckGEP(type, operands))
				return null;
			return new GetElementPtrInst(mContext.GetGEPType(operands[0], operands), type, params operands) { mFlags = flags };
		case FunctionCode.cInstExtractval, FunctionCode.cInstInsertval:
			let isInsert = code == FunctionCode.cInstInsertval;
			let aggregate = TakeTypedValue();
			let value = isInsert ? TakeTypedValue() : null;
			let indices = scope List<uint32>();
			while (HasMore)
			{
				let index = Take();
				if (index > uint32.MaxValue)
					Fail("Invalid value");
				indices.Add((uint32)index);
			}
			if (Failed || indices.IsEmpty || !aggregate.mType.IsAggregate)
				return null;
			let type = ValueIndexInst.GetIndexedType(aggregate.mType, indices);
			if (type == null)
				return null;
			if (!isInsert)
				return new ValueIndexInst(.ExtractValue, type, indices, aggregate);
			return (type == value.mType) ? new ValueIndexInst(.InsertValue, aggregate.mType, indices, aggregate, value) : null;
		case FunctionCode.cInstSelect, FunctionCode.cInstVselect:
			let ifTrue = TakeTypedValue();
			let ifFalse = Failed ? null : TakeValue(ifTrue.mType);
			let condition = (code == FunctionCode.cInstVselect) ? TakeTypedValue() : TakeValue(mContext.Int1Type);
			if (Failed || !condition.mType.ScalarType.IsIntegerOf(1) || ifTrue.mType.IsToken)
				return null;
			if (condition.mType.IsVector && (!ifTrue.mType.IsVector || (ifTrue.mType.WithScalarType(mContext.Int1Type) != condition.mType)))
				return null;
			return WithFlags(new Instruction(.Select, ifTrue.mType, condition, ifTrue, ifFalse));
		case FunctionCode.cInstExtractelt:
			let vector = TakeTypedValue();
			let index = TakeTypedValue();
			if (Failed || !vector.mType.IsVector || !index.mType.IsInteger)
				return null;
			return new Instruction(.ExtractElement, vector.mType.ElementType, vector, index);
		case FunctionCode.cInstInsertelt:
			let vector = TakeTypedValue();
			if (Failed || !vector.mType.IsVector)
				return null;
			let element = TakeValue(vector.mType.ElementType);
			let index = TakeTypedValue();
			return (Failed || !index.mType.IsInteger) ? null : new Instruction(.InsertElement, vector.mType, vector, element, index);
		case FunctionCode.cInstShufflevec:
			let a = TakeTypedValue();
			let b = Failed ? null : TakeValue(a.mType);
			let maskValue = TakeTypedValue();
			let mask = scope List<int32>();
			if (Failed || !GetShuffleMask(a, b, maskValue, mask))
				return null;
			return new ShuffleVectorInst(mContext.GetVector(a.mType.ElementType, maskValue.mType.NumElements, a.mType.IsScalableVector), a, b, mask);
		case FunctionCode.cInstCmp, FunctionCode.cInstCmp2:
			let a = TakeTypedValue();
			let b = Failed ? null : TakeValue(a.mType);
			let predicate = Take();
			if (Failed)
				return null;
			let isFloat = a.mType.IsFPOrFPVector;
			if (isFloat ? (predicate > 15) : ((predicate < 32) || (predicate > 41) || (!a.mType.IsIntOrIntVector && !a.mType.IsPtrOrPtrVector)))
				return null;
			return WithFlags(new CmpInst((.)(isFloat ? predicate : predicate - 32 + (uint64)CmpPredicate.IEQ), a.mType.WithScalarType(mContext.Int1Type), a, b));
		case FunctionCode.cInstRet:
			if (!HasMore)
				return new Instruction(.Ret, voidType);
			let value = TakeTypedValue();
			return Failed ? null : new Instruction(.Ret, voidType, value);
		case FunctionCode.cInstBr:
			let first = TakeBlock();
			if (!HasMore)
				return Failed ? null : new Instruction(.Br, voidType, first);
			let second = TakeBlock();
			let condition = TakeValue(mContext.Int1Type);
			return Failed ? null : new Instruction(.Br, voidType, condition, first, second);
		case FunctionCode.cInstSwitch:
			if (!mRecord.IsEmpty && ((mRecord[0] >> 16) == 0x4B5))
			{
				Unsupported("switch over ranges is");
				return null;
			}
			let type = TakeType();
			if (Failed || !type.IsInteger)
				return null;
			let operands = scope List<Value>();
			operands.Add(TakeValue(type));
			operands.Add(TakeBlock());
			while (HasMore && !Failed)
			{
				let value = GetValue(Take(), type);
				if (!(value is ConstantInt))
					return null;
				operands.Add(value);
				operands.Add(TakeBlock());
			}
			return Failed ? null : new Instruction(.Switch, voidType, params operands);
		case FunctionCode.cInstIndirectbr:
			let type = TakeType();
			if (Failed || !type.IsPointer)
				return null;
			let operands = scope List<Value>();
			operands.Add(TakeValue(type));
			while (HasMore && !Failed)
				operands.Add(TakeBlock());
			return Failed ? null : new Instruction(.IndirectBr, voidType, params operands);
		case FunctionCode.cInstUnreachable: return new Instruction(.Unreachable, voidType);
		case FunctionCode.cInstResume, FunctionCode.cInstFreeze:
			let value = TakeTypedValue();
			if (Failed)
				return null;
			return (code == FunctionCode.cInstResume) ? new Instruction(.Resume, voidType, value) : new Instruction(.Freeze, value.mType, value);
		case FunctionCode.cInstCleanupret, FunctionCode.cInstCatchret:
			let isCleanup = code == FunctionCode.cInstCleanupret;
			let pad = TakeValue(mContext.TokenType);
			let block = (isCleanup && !HasMore) ? null : TakeBlock();
			if (Failed)
				return null;
			let opcode = isCleanup ? Opcode.CleanupRet : Opcode.CatchRet;
			return (block != null) ? new Instruction(opcode, voidType, pad, block) : new Instruction(opcode, voidType, pad);
		case FunctionCode.cInstCatchswitch:
			let parent = TakeValue(mContext.TokenType);
			let count = Take();
			let handlers = scope List<Value>();
			for (uint64 i = 0; (i < count) && !Failed; i++)
				handlers.Add(TakeBlock());
			let unwind = HasMore ? TakeBlock() : null;
			if (Failed || HasMore)
				return null;
			let inst = new CatchSwitchInst(mContext.TokenType, parent);
			inst.AddOperands(handlers);
			if (unwind != null)
			{
				inst.AddOperand(unwind);
				inst.mHasUnwindDest = true;
			}
			return inst;
		case FunctionCode.cInstCleanuppad, FunctionCode.cInstCatchpad:
			let operands = scope List<Value>();
			operands.Add(TakeValue(mContext.TokenType));
			let count = Take();
			for (uint64 i = 0; (i < count) && !Failed; i++)
				operands.Add(TakeTypedValue());
			return Failed ? null : new Instruction((code == FunctionCode.cInstCleanuppad) ? .CleanupPad : .CatchPad, mContext.TokenType, params operands);
		case FunctionCode.cInstPhi: return ReadPhi();
		case FunctionCode.cInstLandingpad: return ReadLandingPad();
		case FunctionCode.cInstAlloca: return ReadAlloca();
		case FunctionCode.cInstLoad, FunctionCode.cInstLoadatomic: return ReadLoad(code == FunctionCode.cInstLoadatomic);
		case FunctionCode.cInstStore, FunctionCode.cInstStoreatomic: return ReadStore(code == FunctionCode.cInstStoreatomic);
		case FunctionCode.cInstCmpxchg: return ReadCmpXchg();
		case FunctionCode.cInstAtomicrmw: return ReadAtomicRMW();
		case FunctionCode.cInstFence:
			let ordering = TakeOrdering();
			let syncScope = TakeScope();
			if (Failed || (ordering == .NotAtomic) || (ordering == .Unordered) || (ordering == .Monotonic))
			{
				delete syncScope;
				return null;
			}
			return new MemoryInst(.Fence, voidType) { mOrdering = ordering, mSyncScope = syncScope };
		case FunctionCode.cInstCall, FunctionCode.cInstInvoke, FunctionCode.cInstCallbr: return ReadCall(code);
		case FunctionCode.cInstVaarg:
			let listType = TakeType();
			if (Failed || !listType.IsPointer)
				return null;
			let list = TakeValue(listType);
			let type = TakeType();
			return (Failed || !type.IsFirstClass) ? null : new Instruction(.VAArg, type, list);
		case FunctionCode.cInstGepOld, FunctionCode.cInstInboundsGepOld, FunctionCode.cInstStoreOld, FunctionCode.cInstStoreatomicOld,
			FunctionCode.cInstCmpxchgOld, FunctionCode.cInstAtomicrmwOld, FunctionCode.cInstLandingpadOld:
			Unsupported(scope $"old form of an instruction (record {code}) is");
			return null;
		default:
			Fail("Invalid value");
			return null;
		}
	}

	/// Applies the flags that may close the record.
	Instruction WithFlags(Instruction inst)
	{
		inst.mFlags = DecodeFlags(inst.mOpcode, TakeOptional(), inst.IsFPMathOperator);
		return inst;
	}

	Instruction ReadPhi()
	{
		let type = TakeType();
		if (Failed || !type.IsFirstClass || type.IsLabel || type.IsMetadata)
			return null;
		// The flags make the number of elements even.
		let hasFlags = (mRecord.Count & 1) == 0;
		let operands = scope List<Value>();
		let seen = scope Dictionary<Value, Value>();
		while ((mNext + 1 < mRecord.Count) && !Failed)
		{
			// Forward references are common here, so the distances are signed.
			let id = (uint32)mValues.Count &- (uint32)DecodeSigned(Take());
			let block = TakeBlock();
			// The first value counts for all edges from the same block.
			if (!seen.TryGetValue(block, var value) && !Failed)
			{
				value = GetValue(id, type);
				seen[block] = value;
			}
			operands.Add(value);
			operands.Add(block);
		}
		if (Failed)
			return null;
		let phi = new PHINode(type, operands.Count / 2);
		phi.AddOperands(operands);
		return hasFlags ? WithFlags(phi) : phi;
	}

	Instruction ReadLandingPad()
	{
		let type = TakeType();
		let isCleanup = Take() != 0;
		let count = Take();
		let clauses = scope List<Value>();
		for (uint64 i = 0; (i < count) && !Failed; i++)
		{
			let isFilter = Take() != 0;
			let clause = TakeTypedValue();
			if (Failed || (clause.mType.IsArray != isFilter) || !(clause is Constant))
				return null;
			clauses.Add(clause);
		}
		if (Failed || !type.IsFirstClass)
			return null;
		let inst = new LandingPadInst(type);
		inst.mCleanup = isCleanup;
		inst.AddOperands(clauses);
		return inst;
	}

	/// Something a pointer can point to.
	static bool IsLoadable(IRType type) => !type.IsVoid && !type.IsLabel && !type.IsMetadata && !type.IsToken && !type.IsFunction && (type.mKind != .X86AMX);

	Instruction ReadAlloca()
	{
		let type = TakeType();
		let countType = TakeType();
		let count = Failed ? null : GetValue(Take(), countType);
		let bits = Take();
		let space = HasMore ? TakeAddressSpace() : mModule.mDataLayout.mAllocaAddressSpace;
		if (Failed)
			return null;
		if ((bits & (1 << 6)) == 0)
		{
			Unsupported("alloca with a typed pointer is");
			return null;
		}
		if (!countType.IsInteger || !IsLoadable(type))
			return null;
		var align = DecodeAlign((bits & 31) | ((bits >> 8) << 5));
		if (align == 0)
		{
			if (!type.IsSized)
			{
				Fail("alloca of unsized type");
				return null;
			}
			align = mModule.mDataLayout.PreferredAlign(type);
		}
		let inst = new AllocaInst(mContext.GetPointer(space), type, count, align);
		inst.mInAlloca = (bits & (1 << 5)) != 0;
		inst.mSwiftError = (bits & (1 << 7)) != 0;
		return inst;
	}

	/// The alignment, the volatile flag, and for atomic operations the ordering and the scope. False when they do not suit.
	bool TakeMemoryInfo(MemoryInst inst, IRType type, bool isAtomic, AtomicOrdering invalidOrdering)
	{
		inst.mAlign = DecodeAlign(Take());
		inst.mFlags = (Take() != 0) ? .Volatile : .None;
		if (isAtomic)
		{
			inst.mOrdering = TakeOrdering();
			inst.mSyncScope = TakeScope();
			if ((inst.mOrdering == .NotAtomic) || (inst.mOrdering == invalidOrdering) || (inst.mOrdering == .AcquireRelease) || (inst.mAlign == 0))
				Fail("Invalid record");
		}
		else if (inst.mAlign == 0)
		{
			if (type.IsSized)
				inst.mAlign = mModule.mDataLayout.ABIAlign(type);
			else
				Fail("load or store of unsized type");
		}
		return !Failed;
	}

	Instruction ReadLoad(bool isAtomic)
	{
		let pointer = TakeTypedValue();
		if (mRecord.Count - mNext < (isAtomic ? 5 : 3))
		{
			Unsupported("load with a typed pointer is");
			return null;
		}
		let type = TakeType();
		if (Failed || !pointer.mType.IsPointer || !IsLoadable(type) || !type.IsFirstClass)
			return null;
		let inst = new MemoryInst(.Load, type, pointer);
		TakeMemoryInfo(inst, type, isAtomic, .Release);
		return inst;
	}

	Instruction ReadStore(bool isAtomic)
	{
		let pointer = TakeTypedValue();
		let value = TakeTypedValue();
		if (Failed || !pointer.mType.IsPointer || !IsLoadable(value.mType) || !value.mType.IsFirstClass)
			return null;
		let inst = new MemoryInst(.Store, mContext.VoidType, value, pointer);
		TakeMemoryInfo(inst, value.mType, isAtomic, .Acquire);
		return inst;
	}

	/// Atomic operations are aligned to their size unless they say otherwise.
	bool SetAtomicAlign(MemoryInst inst, IRType type, uint64 align)
	{
		inst.mAlign = align;
		if (align == 0)
		{
			let size = type.IsSized ? mModule.mDataLayout.StoreSize(type) : 0;
			if (!MathExtras.IsPowerOf2(size))
			{
				Fail("Invalid record");
				return false;
			}
			inst.mAlign = size;
		}
		return true;
	}

	Instruction ReadCmpXchg()
	{
		let pointer = TakeTypedValue();
		let expected = TakeTypedValue();
		let value = Failed ? null : TakeValue(expected.mType);
		let isVolatile = Take() != 0;
		let ordering = TakeOrdering();
		if (Failed || !pointer.mType.IsPointer || !IsLoadable(value.mType) || !value.mType.IsFirstClass)
			return null;
		let inst = new MemoryInst(.AtomicCmpXchg, mContext.GetStruct(scope IRType[](value.mType, mContext.Int1Type)), pointer, expected, value);
		inst.mFlags = isVolatile ? .Volatile : .None;
		inst.mOrdering = ordering;
		inst.mSyncScope = TakeScope();
		let failure = TakeOrdering();
		inst.mFailureOrdering = failure;
		inst.mWeak = Take() != 0;
		if ((ordering == .NotAtomic) || (ordering == .Unordered))
			Fail("Invalid cmpxchg success ordering");
		if ((failure == .NotAtomic) || (failure == .Unordered) || (failure == .Release) || (failure == .AcquireRelease))
			Fail("Invalid cmpxchg failure ordering");
		SetAtomicAlign(inst, value.mType, DecodeAlign(TakeOptional()));
		return inst;
	}

	Instruction ReadAtomicRMW()
	{
		let pointer = TakeTypedValue();
		let value = TakeTypedValue();
		let code = Take();
		let isVolatile = Take() != 0;
		let ordering = TakeOrdering();
		if (Failed || !pointer.mType.IsPointer || !IsLoadable(value.mType) || !value.mType.IsFirstClass)
			return null;
		let operation = BitcodeEncoding.IndexOf(BitcodeEncoding.cRMWOperations, code);
		if ((operation < 0) || (ordering == .NotAtomic) || (ordering == .Unordered))
			return null;
		let inst = new MemoryInst(.AtomicRMW, value.mType, pointer, value);
		inst.mFlags = isVolatile ? .Volatile : .None;
		inst.mOrdering = ordering;
		inst.mSyncScope = TakeScope();
		inst.mOperation = (.)operation;
		SetAtomicAlign(inst, value.mType, DecodeAlign(TakeOptional()));
		return inst;
	}

	Instruction ReadCall(uint32 code)
	{
		let isCall = code == FunctionCode.cInstCall;
		let isInvoke = code == FunctionCode.cInstInvoke;
		let attributes = GetAttributes(Take());
		let bits = Take();
		uint64 fastMath = 0;
		if (isCall && ((bits & (1 << 17)) != 0))
		{
			fastMath = Take();
			if ((fastMath & 0xFF) == 0)
				Fail("Fast math flags indicator set for call with no FMF");
		}
		let destinations = scope List<Value>();
		if (!isCall)
		{
			destinations.Add(TakeBlock());
			let count = isInvoke ? 1 : Take();
			for (uint64 i = 0; (i < count) && !Failed; i++)
				destinations.Add(TakeBlock());
		}
		if ((bits & (isInvoke ? 1 << 13 : 1 << 15)) == 0)
		{
			Unsupported("call without its function type is");
			return null;
		}
		let type = TakeType();
		if (!Failed && !type.IsFunction)
			Fail("Explicit call type is not a function type");
		let callee = TakeTypedValue();
		if (Failed)
			return null;
		if (!callee.mType.IsPointer)
		{
			Fail("Callee is not a pointer type");
			return null;
		}
		let args = scope List<Value>();
		for (int i = 0; (i < type.NumParams) && !Failed; i++)
			args.Add(type.GetParam(i).IsLabel ? TakeBlock() : TakeValue(type.GetParam(i)));
		if (HasMore && !type.mVarArg)
			Fail("Invalid record");
		while (HasMore && !Failed)
			args.Add(TakeTypedValue());
		if (Failed)
			return null;

		let call = new CallBase(isCall ? .Call : isInvoke ? .Invoke : .CallBr, type, callee, args);
		if (!isCall)
			call.AddDestinations(params destinations);
		for (let bundle in mBundles)
		{
			// These have no effect unless they name a function.
			if ((bundle.mTag != "clang.arc.attachedcall") || !bundle.mInputs.IsEmpty)
				call.AddBundle(bundle.mTag, bundle.mInputs);
		}
		ClearAndDeleteItems!(mBundles);
		if (attributes != null)
			call.mAttributes.CopyFrom(attributes);
		call.mCallingConv = (uint32)((isInvoke ? bits : bits >> 1) & 0x3FF);
		CheckElementTypes(call);
		if (!isCall)
			return call;
		call.mTailKind = ((bits & (1 << 16)) != 0) ? .NoTail : ((bits & (1 << 14)) != 0) ? .MustTail : ((bits & 1) != 0) ? .Tail : .None;
		if (fastMath != 0)
		{
			if (!call.IsFPMathOperator)
				Fail("Fast-math-flags specified for call without floating-point scalar or vector return type");
			call.mFlags = DecodeFlags(.Call, fastMath, true);
		}
		let name = call.IntrinsicName;
		mSeenDebugIntrinsic |= (name == "llvm.dbg.value") || (name == "llvm.dbg.declare") || (name == "llvm.dbg.assign");
		return call;
	}

	/// Pointers whose element type matters need an attribute with it. Once it was part of the pointer type.
	void CheckElementTypes(CallBase call)
	{
		if (let inlineAsm = call.Callee as InlineAsm)
		{
			var argument = 0;
			for (let text in inlineAsm.mConstraints.Split(',', .RemoveEmptyEntries))
			{
				let isOutput = text.StartsWith('=');
				let isIndirect = text.StartsWith('*') || text.StartsWith("=*");
				if (text.StartsWith('~') || text.StartsWith('!') || (isOutput && !isIndirect))
					continue;
				if (isIndirect && !call.mAttributes.HasParam(argument, .ElementType))
					Fail("Missing element type for inline asm upgrade");
				argument++;
			}
		}
		let intrinsic = call.CalledFunction?.mIntrinsic;
		if (intrinsic == null)
			return;
		switch (intrinsic.mName)
		{
		case "llvm.preserve.array.access.index", "llvm.preserve.struct.access.index", "llvm.aarch64.ldaxr", "llvm.aarch64.ldxr", "llvm.arm.ldaex",
			"llvm.arm.ldrex":
			if (!call.mAttributes.HasParam(0, .ElementType))
				Fail("Missing element type for elementtype upgrade");
		case "llvm.aarch64.stlxr", "llvm.aarch64.stxr", "llvm.arm.stlex", "llvm.arm.strex":
			if (!call.mAttributes.HasParam(1, .ElementType))
				Fail("Missing element type for elementtype upgrade");
		}
	}

	// After reading

	/// Hands what does not belong to the module yet to the context.
	void Abandon()
	{
		for (let standIn in mForward.Values)
			mContext.Own(standIn);
		for (let blocks in mFunctionBlocks.Values)
		{
			for (let block in blocks)
			{
				if ((block != null) && (block.mFunc == null))
					mContext.Own(block);
			}
		}
	}

	/// Merges equal nodes and brings the module up to date.
	void Finish(AutoUpgrade upgrade)
	{
		if (mSeenDebugIntrinsic && mSeenDebugRecord)
		{
			upgrade.mError.Set("Mixed debug intrinsics and debug records in bitcode module!");
			return;
		}
		NodeUniquer.Run(mModule, mNodes);
		mContext.UnwrapMetadataValues();
		for (let func in mModule.mFunctions)
		{
			let isStrict = func.mAttributes.HasFn(.StrictFP);
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					let tag = inst.GetMetadata((.)MDKind.TBAA);
					if (tag != null)
						inst.SetMetadata((.)MDKind.TBAA, upgrade.UpgradeTBAA(tag));
					let loop = inst.GetMetadata((.)MDKind.Loop);
					if ((loop != null) && mSeenOldLoopTag)
						inst.SetMetadata((.)MDKind.Loop, upgrade.UpgradeLoop(loop));
					if (HasWrongWeights(inst))
						inst.SetMetadata((.)MDKind.Prof, null);
					let call = inst as CallBase;
					if (call == null)
						continue;
					RemoveIncompatible(call.mAttributes, call.mType, scope (index) => (index < call.mNumArgs) ? call.GetOperand(index).mType : null);
					if (!isStrict && call.mAttributes.HasFn(.StrictFP))
					{
						let builder = scope AttrBuilder();
						builder.AddAll(call.mAttributes.mFn);
						builder.Remove(.StrictFP);
						builder.Add(new IRAttribute(.NoBuiltin));
						call.mAttributes.mFn = builder.Build(mContext);
					}
				}
			}
			RemoveIncompatible(func.mAttributes, func.ReturnType, scope (index) => (index < func.mArgs.Count) ? func.mArgs[index].mType : null);
			// Once a way to set the section.
			let section = func.mAttributes.mFn?.Get("implicit-section-name");
			if (section != null)
			{
				delete func.mSection;
				func.mSection = new .(section.mString);
				let builder = scope AttrBuilder();
				builder.AddAll(func.mAttributes.mFn);
				builder.Remove("implicit-section-name");
				func.mAttributes.mFn = builder.Build(mContext);
			}
		}
		if (!Verifier.HasValidTBAA(mModule))
		{
			for (let func in mModule.mFunctions)
			{
				for (let block in func.Blocks)
				{
					for (let inst in block.Instructions)
						inst.SetMetadata((.)MDKind.TBAA, null);
				}
			}
		}
		upgrade.UpgradeGlobalVariables();
		upgrade.UpgradeModule(true);
	}

	/// Drops attributes that do not go with the type they are on.
	void RemoveIncompatible(AttributeList attributes, IRType returnType, delegate IRType(int index) getType)
	{
		AttributeSet Filter(AttributeSet set, IRType type)
		{
			if ((set == null) || (type == null))
				return set;
			let builder = scope AttrBuilder();
			bool changed = false;
			for (let attr in set.mAttrs)
			{
				if (Verifier.IsIncompatible(attr.mKind, attr, type))
					changed = true;
				else
					builder.AddCopy(attr);
			}
			return changed ? builder.Build(mContext) : set;
		}
		attributes.mRet = Filter(attributes.mRet, returnType);
		for (int i < attributes.mParams.Count)
			attributes.mParams[i] = Filter(attributes.mParams[i], getType(i));
	}

	/// Branch weights whose number does not match the instruction were once let through.
	static bool HasWrongWeights(Instruction inst)
	{
		let node = inst.GetMetadata((.)MDKind.Prof);
		if ((node == null) || node.mOperands.IsEmpty)
			return false;
		let name = node.mOperands[0] as MDString;
		if ((name == null) || (name.mString != "branch_weights"))
			return false;
		int expected;
		switch (inst.mOpcode)
		{
		case .Br, .Switch, .IndirectBr: expected = inst.NumSuccessors;
		case .Call: expected = 1;
		case .Select: expected = 2;
		default: return false;
		}
		let origin = (node.mOperands.Count > 1) ? node.mOperands[1] as MDString : null;
		return node.mOperands.Count != expected + (((origin != null) && (origin.mString == "expected")) ? 2 : 1);
	}
}
