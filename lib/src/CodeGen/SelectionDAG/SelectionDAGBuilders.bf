// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAG.cpp (functions that make nodes without folding) and llvm/include/llvm/CodeGen/SelectionDAG.h
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.CodeGen;

extension SelectionDAG
{
	public uint64 GetEVTAlign(EVT type) => mDataLayout.ABIAlign((type == .iPTR) ? mContext.GetPointer(0) : type.GetType(mContext));
	/// Whether the block that is being selected should become small, by an attribute or the profile.
	public bool ShouldOptForSize => mOptForSize;

	// Constants

	public SDValue GetConstant(uint64 value, SDLoc loc, EVT type, bool isTarget = false, bool isOpaque = false) =>
		GetConstant(APInt(type.ScalarBits, value), loc, type, isTarget, isOpaque);
	public SDValue GetSignedConstant(int64 value, SDLoc loc, EVT type, bool isTarget = false, bool isOpaque = false) =>
		GetConstant(APInt(type.ScalarBits, (uint64)value, true), loc, type, isTarget, isOpaque);
	public SDValue GetAllOnesConstant(SDLoc loc, EVT type, bool isTarget = false, bool isOpaque = false) =>
		GetConstant(APInt.AllOnes(type.ScalarBits), loc, type, isTarget, isOpaque);

	/// For a vector type, a vector of equal elements.
	public SDValue GetConstant(APInt value, SDLoc loc, EVT type, bool isTarget = false, bool isOpaque = false)
	{
		Runtime.Assert(type.IsInteger, "an integer constant must have an integer type");
		var value;
		var elementType = type.Scalar;
		if (type.IsVector)
		{
			let action = mTLI.GetTypeAction(elementType);
			if (action == .PromoteInteger)
			{
				// The elements will be promoted, so make them so at once. This is not lossy, since the operands of BUILD_VECTOR may be wider.
				let promoted = mTLI.GetTypeToTransformTo(elementType);
				value = mTLI.IsSExtCheaperThanZExt(elementType, promoted) ? value.SExtOrTrunc(promoted.Bits) : value.ZExtOrTrunc(promoted.Bits);
				elementType = promoted;
			}
			else if (mNewNodesMustHaveLegalTypes && (action == .ExpandInteger))
				return GetSplitConstant(value, loc, type, isTarget, isOpaque);
		}
		Runtime.Assert(value.Width == elementType.Bits, "the constant has another width than its type");
		let constant = (ConstantInt)mContext.GetInt(mContext.GetInt(value.Width), value);
		let result = Intern(new:mAlloc ConstantSDNode(isTarget, isOpaque, constant, GetVTList(elementType)), .(), loc).Value();
		return type.IsVector ? GetSplat(type, loc, result) : result;
	}

	/// A vector whose elements are too wide for the target, made of the parts of the elements.
	SDValue GetSplitConstant(APInt value, SDLoc loc, EVT type, bool isTarget, bool isOpaque)
	{
		let partType = mTLI.GetTypeToTransformTo(type.Scalar);
		let partBits = partType.Bits;
		let parts = scope List<SDValue>();
		if (type.IsScalableVector || mTLI.IsOperationLegal(ISD.SPLAT_VECTOR, type))
		{
			for (int i < type.ScalarBits / partBits)
				parts.Add(GetConstant(value.Extract(partBits, i * partBits), loc, partType, isTarget, isOpaque));
			return GetNode(ISD.SPLAT_VECTOR_PARTS, loc, type, parts);
		}
		let partCount = type.Bits / partBits;
		let partVector = EVT.Vector(partType, partCount);
		let perElement = partCount / type.Count;
		for (int i < perElement)
			parts.Add(GetConstant(value.Extract(partBits, i * partBits), loc, partType, isTarget, isOpaque));
		let operands = scope List<SDValue>();
		for (int element < type.Count)
		{
			for (int i < perElement)
				operands.Add(parts[mDataLayout.mBigEndian ? perElement - 1 - i : i]);
		}
		return GetNode(ISD.BITCAST, loc, type, GetBuildVector(partVector, loc, operands));
	}

	public SDValue GetTargetConstant(uint64 value, SDLoc loc, EVT type, bool isOpaque = false) => GetConstant(value, loc, type, true, isOpaque);
	public SDValue GetTargetConstant(APInt value, SDLoc loc, EVT type, bool isOpaque = false) => GetConstant(value, loc, type, true, isOpaque);
	public SDValue GetSignedTargetConstant(int64 value, SDLoc loc, EVT type, bool isOpaque = false) => GetSignedConstant(value, loc, type, true, isOpaque);
	public SDValue GetIntPtrConstant(uint64 value, SDLoc loc, bool isTarget = false) => GetConstant(value, loc, mTLI.GetPointerTy(mDataLayout), isTarget);
	public SDValue GetVectorIdxConstant(uint64 value, SDLoc loc, bool isTarget = false) => GetConstant(value, loc, mTLI.GetVectorIdxTy(mDataLayout), isTarget);
	/// For shifts of values of the type.
	public SDValue GetShiftAmountConstant(uint64 value, EVT type, SDLoc loc) => GetConstant(value, loc, mTLI.GetShiftAmountTy(type, mDataLayout));
	public SDValue GetShiftAmountConstant(APInt value, EVT type, SDLoc loc)
	{
		Runtime.Assert(value.LimitedValue() < (uint64)type.ScalarBits, "the shift amount is out of range");
		return GetShiftAmountConstant(value.ZExtValue, type, loc);
	}
	/// The result of a comparison of values of operandType.
	public SDValue GetBoolConstant(bool value, SDLoc loc, EVT type, EVT operandType)
	{
		if (!value)
			return GetConstant(0, loc, type);
		return (mTLI.GetBooleanContents(operandType) == .ZeroOrNegativeOne) ? GetAllOnesConstant(loc, type) : GetConstant(1, loc, type);
	}

	public SDValue GetConstantFP(APFloat value, SDLoc loc, EVT type, bool isTarget = false)
	{
		Runtime.Assert(type.IsFloatingPoint, "a floating point constant must have a floating point type");
		let elementType = type.Scalar;
		let constant = (ConstantFP)mContext.GetFP(elementType.GetType(mContext), value);
		let result = Intern(new:mAlloc ConstantFPSDNode(isTarget, constant, GetVTList(elementType)), .(), loc).Value();
		return type.IsVector ? GetSplat(type, loc, result) : result;
	}
	public SDValue GetConstantFP(double value, SDLoc loc, EVT type, bool isTarget = false) =>
		GetConstantFP(APFloat.FromDouble(value).Convert(type.Scalar.FloatKind), loc, type, isTarget);
	public SDValue GetTargetConstantFP(double value, SDLoc loc, EVT type) => GetConstantFP(value, loc, type, true);
	public SDValue GetTargetConstantFP(APFloat value, SDLoc loc, EVT type) => GetConstantFP(value, loc, type, true);

	// Addresses and other leaves

	public SDValue GetGlobalAddress(GlobalValue global, SDLoc loc, EVT type, int64 offset = 0, bool isTarget = false, uint32 targetFlags = 0)
	{
		Runtime.Assert((targetFlags == 0) || isTarget, "only target nodes have target flags");
		var offset;
		let bits = mDataLayout.PointerBits(global.mType.AddressSpace);
		if (bits < 64)
			offset = (offset << (64 - bits)) >> (64 - bits);
		let isThreadLocal = global.mThreadLocal != default;
		let opcode = isThreadLocal ? (isTarget ? ISD.TargetGlobalTLSAddress : ISD.GlobalTLSAddress) : (isTarget ? ISD.TargetGlobalAddress : ISD.GlobalAddress);
		return Intern(new:mAlloc GlobalAddressSDNode(opcode, loc, global, GetVTList(type), offset, targetFlags), .(), loc).Value();
	}
	public SDValue GetTargetGlobalAddress(GlobalValue global, SDLoc loc, EVT type, int64 offset = 0, uint32 targetFlags = 0) =>
		GetGlobalAddress(global, loc, type, offset, true, targetFlags);

	public SDValue GetDeactivationSymbol(GlobalValue global) => Intern(new:mAlloc DeactivationSymbolSDNode(global, GetVTList(MVT.Untyped)), .(), .()).Value();

	public SDValue GetFrameIndex(int index, EVT type, bool isTarget = false) => Intern(new:mAlloc FrameIndexSDNode(index, GetVTList(type), isTarget), .(), .()).Value();
	public SDValue GetTargetFrameIndex(int index, EVT type) => GetFrameIndex(index, type, true);

	public SDValue GetJumpTable(int index, EVT type, bool isTarget = false, uint32 targetFlags = 0)
	{
		Runtime.Assert((targetFlags == 0) || isTarget, "only target nodes have target flags");
		return Intern(new:mAlloc JumpTableSDNode(index, GetVTList(type), isTarget, targetFlags), .(), .()).Value();
	}
	public SDValue GetTargetJumpTable(int index, EVT type, uint32 targetFlags = 0) => GetJumpTable(index, type, true, targetFlags);
	public SDValue GetJumpTableDebugInfo(int index, SDValue chain, SDLoc loc) =>
		GetNode(ISD.JUMP_TABLE_DEBUG_INFO, loc, MVT.Other, chain, GetTargetConstant((uint64)index, loc, mTLI.GetPointerTy(mDataLayout), true));

	/// With alignment 0, that of the type.
	public SDValue GetConstantPool(Constant constant, EVT type, uint64 alignment = 0, int offset = 0, bool isTarget = false, uint32 targetFlags = 0)
	{
		Runtime.Assert((targetFlags == 0) || isTarget, "only target nodes have target flags");
		var alignment;
		if (alignment == 0)
			alignment = ShouldOptForSize ? mDataLayout.ABIAlign(constant.mType) : mDataLayout.PreferredAlign(constant.mType);
		return Intern(new:mAlloc ConstantPoolSDNode(isTarget, constant, GetVTList(type), offset, alignment, targetFlags), .(), .()).Value();
	}
	public SDValue GetTargetConstantPool(Constant constant, EVT type, uint64 alignment = 0, int offset = 0, uint32 targetFlags = 0) =>
		GetConstantPool(constant, type, alignment, offset, true, targetFlags);

	public SDValue GetTargetIndex(int index, EVT type, int64 offset = 0, uint32 targetFlags = 0) =>
		Intern(new:mAlloc TargetIndexSDNode(index, GetVTList(type), offset, targetFlags), .(), .()).Value();

	public SDValue GetBasicBlock(MachineBasicBlock block) => Intern(new:mAlloc BasicBlockSDNode(block, GetVTList(MVT.Other)), .(), .()).Value();

	public SDValue GetValueType(EVT type)
	{
		if (mTypeNodes.TryGetValue(type, let existing))
			return existing.Value();
		let node = new:mAlloc VTSDNode(type, GetVTList(MVT.Other));
		mTypeNodes.Add(type, node);
		InsertNode(node);
		return node.Value();
	}

	public SDValue GetExternalSymbol(StringView symbol, EVT type)
	{
		if (mExternalSymbols.TryGetValue(scope String(symbol), let existing))
			return existing.Value();
		let node = new:mAlloc ExternalSymbolSDNode(false, mMF.CreateSymbolName(symbol), 0, GetVTList(type));
		mExternalSymbols.Add(node.mSymbol, node);
		InsertNode(node);
		return node.Value();
	}

	public SDValue GetTargetExternalSymbol(StringView symbol, EVT type, uint32 targetFlags = 0)
	{
		for (let existing in mTargetSymbolNodes)
		{
			if ((existing.mSymbol == symbol) && (existing.mTargetFlags == targetFlags))
				return existing.Value();
		}
		let node = new:mAlloc ExternalSymbolSDNode(true, mMF.CreateSymbolName(symbol), targetFlags, GetVTList(type));
		mTargetSymbolNodes.Add(node);
		InsertNode(node);
		return node.Value();
	}

	public SDValue GetMCSymbol(MCSymbol symbol, EVT type)
	{
		if (mMCSymbols.TryGetValue(symbol, let existing))
			return existing.Value();
		let node = new:mAlloc MCSymbolSDNode(symbol, GetVTList(type));
		mMCSymbols.Add(symbol, node);
		InsertNode(node);
		return node.Value();
	}

	public SDValue GetCondCode(CondCode condition)
	{
		var node = mCondCodeNodes[(int)condition];
		if (node == null)
		{
			node = new:mAlloc CondCodeSDNode(condition, GetVTList(MVT.Other));
			mCondCodeNodes[(int)condition] = node;
			InsertNode(node);
		}
		return node.Value();
	}

	public SDValue GetRegister(Register register, EVT type) => Intern(new:mAlloc RegisterSDNode(register, GetVTList(type)), .(), .()).Value();
	public SDValue GetRegisterMask(uint8* mask) => Intern(new:mAlloc RegisterMaskSDNode(mask, GetVTList(MVT.Untyped)), .(), .()).Value();
	public SDValue GetBlockAddress(BlockAddress address, EVT type, int64 offset = 0, bool isTarget = false, uint32 targetFlags = 0) =>
		Intern(new:mAlloc BlockAddressSDNode(isTarget ? ISD.TargetBlockAddress : ISD.BlockAddress, GetVTList(type), address, offset, targetFlags), .(), .()).Value();
	public SDValue GetTargetBlockAddress(BlockAddress address, EVT type, int64 offset = 0, uint32 targetFlags = 0) => GetBlockAddress(address, type, offset, true, targetFlags);
	/// The value may be null.
	public SDValue GetSrcValue(Value value) => Intern(new:mAlloc SrcValueSDNode(value, GetVTList(MVT.Other)), .(), .()).Value();
	public SDValue GetMDNode(MDNode node) => Intern(new:mAlloc MDNodeSDNode(node, GetVTList(MVT.Other)), .(), .()).Value();

	public SDValue GetLabelNode(int32 opcode, SDLoc loc, SDValue root, MCSymbol label)
	{
		SDValue[?] operands = .(root);
		return Intern(new:mAlloc LabelSDNode(opcode, loc, GetVTList(MVT.Other), label), operands, .()).Value();
	}
	public SDValue GetEHLabel(SDLoc loc, SDValue root, MCSymbol label) => GetLabelNode(ISD.EH_LABEL, loc, root, label);

	public SDValue GetUndef(EVT type) => GetNode(ISD.UNDEF, .(), type);
	public SDValue GetPoison(EVT type) => GetNode(ISD.POISON, .(), type);
	public SDValue GetGlobalOffsetTable(EVT type) => GetNode(ISD.GLOBAL_OFFSET_TABLE, .(), type);

	// Copies of registers and calls. The glue may be null.

	public SDValue GetCopyToReg(SDValue chain, SDLoc loc, Register register, SDValue value) =>
		GetNode(ISD.CopyToReg, loc, MVT.Other, chain, GetRegister(register, value.Type), value);
	public SDValue GetCopyToReg(SDValue chain, SDLoc loc, Register register, SDValue value, SDValue glue) =>
		GetCopyToReg(chain, loc, GetRegister(register, value.Type), value, glue);
	public SDValue GetCopyToReg(SDValue chain, SDLoc loc, SDValue register, SDValue value, SDValue glue)
	{
		SDValue[?] operands = .(chain, register, value, glue);
		return GetNode(ISD.CopyToReg, loc, GetVTList(MVT.Other, MVT.Glue), Span<SDValue>(&operands, glue.IsValid ? 4 : 3));
	}
	public SDValue GetCopyFromReg(SDValue chain, SDLoc loc, Register register, EVT type)
	{
		SDValue[?] operands = .(chain, GetRegister(register, type));
		return GetNode(ISD.CopyFromReg, loc, GetVTList(type, MVT.Other), Span<SDValue>(&operands, 2));
	}
	public SDValue GetCopyFromReg(SDValue chain, SDLoc loc, Register register, EVT type, SDValue glue)
	{
		SDValue[?] operands = .(chain, GetRegister(register, type), glue);
		return GetNode(ISD.CopyFromReg, loc, GetVTList(type, MVT.Other, MVT.Glue), Span<SDValue>(&operands, glue.IsValid ? 3 : 2));
	}

	public SDValue GetCallSeqStart(SDValue chain, uint64 inSize, uint64 outSize, SDLoc loc)
	{
		SDValue[?] operands = .(chain, GetIntPtrConstant(inSize, loc, true), GetIntPtrConstant(outSize, loc, true));
		return GetNode(ISD.CALLSEQ_START, loc, GetVTList(MVT.Other, MVT.Glue), Span<SDValue>(&operands, 3));
	}
	public SDValue GetCallSeqEnd(SDValue chain, SDValue size1, SDValue size2, SDValue glue, SDLoc loc)
	{
		SDValue[?] operands = .(chain, size1, size2, glue);
		return GetNode(ISD.CALLSEQ_END, loc, GetVTList(MVT.Other, MVT.Glue), Span<SDValue>(&operands, glue.IsValid ? 4 : 3));
	}
	public SDValue GetCallSeqEnd(SDValue chain, uint64 size1, uint64 size2, SDValue glue, SDLoc loc) =>
		GetCallSeqEnd(chain, GetIntPtrConstant(size1, loc, true), GetIntPtrConstant(size2, loc, true), glue, loc);

	// Conversions

	public SDValue GetFPExtendOrRound(SDValue value, SDLoc loc, EVT type) => type.BitsGT(value.Type) ? GetNode(ISD.FP_EXTEND, loc, type, value) :
		GetNode(ISD.FP_ROUND, loc, type, value, GetIntPtrConstant(0, loc, true));
	/// The chain comes second.
	public (SDValue value, SDValue chain) GetStrictFPExtendOrRound(SDValue value, SDValue chain, SDLoc loc, EVT type)
	{
		SDValue[?] operands = .(chain, value, GetIntPtrConstant(0, loc, true));
		let isExtend = type.BitsGT(value.Type);
		let result = GetNode(isExtend ? ISD.STRICT_FP_EXTEND : ISD.STRICT_FP_ROUND, loc, GetVTList(type, MVT.Other), Span<SDValue>(&operands, isExtend ? 2 : 3));
		return (result, result.GetValue(1));
	}
	public SDValue GetAnyExtOrTrunc(SDValue value, SDLoc loc, EVT type) => GetNode(type.BitsGT(value.Type) ? ISD.ANY_EXTEND : ISD.TRUNCATE, loc, type, value);
	public SDValue GetSExtOrTrunc(SDValue value, SDLoc loc, EVT type) => GetNode(type.BitsGT(value.Type) ? ISD.SIGN_EXTEND : ISD.TRUNCATE, loc, type, value);
	public SDValue GetZExtOrTrunc(SDValue value, SDLoc loc, EVT type) => GetNode(type.BitsGT(value.Type) ? ISD.ZERO_EXTEND : ISD.TRUNCATE, loc, type, value);
	/// The opcode is that of an extension.
	public SDValue GetExtOrTrunc(SDValue value, SDLoc loc, EVT type, int32 opcode) => GetNode(type.BitsGT(value.Type) ? opcode : ISD.TRUNCATE, loc, type, value);
	public SDValue GetExtOrTrunc(bool isSigned, SDValue value, SDLoc loc, EVT type) => isSigned ? GetSExtOrTrunc(value, loc, type) : GetZExtOrTrunc(value, loc, type);
	SDValue GetAsInteger(SDValue value) => GetBitcast(.Integer(value.Bits), value);
	public SDValue GetBitcastedAnyExtOrTrunc(SDValue value, SDLoc loc, EVT type) => (value.Type == type) ? value : GetAnyExtOrTrunc(GetAsInteger(value), loc, type);
	public SDValue GetBitcastedSExtOrTrunc(SDValue value, SDLoc loc, EVT type) => (value.Type == type) ? value : GetSExtOrTrunc(GetAsInteger(value), loc, type);
	public SDValue GetBitcastedZExtOrTrunc(SDValue value, SDLoc loc, EVT type) => (value.Type == type) ? value : GetZExtOrTrunc(GetAsInteger(value), loc, type);
	/// Extends the result of a comparison of values of operandType.
	public SDValue GetBoolExtOrTrunc(SDValue value, SDLoc loc, EVT type, EVT operandType) => type.BitsLE(value.Type) ? GetNode(ISD.TRUNCATE, loc, type, value) :
		GetNode(TargetLoweringBase.GetExtendForContent(mTLI.GetBooleanContents(operandType)), loc, type, value);

	/// Clears the bits that the type does not have.
	public SDValue GetZeroExtendInReg(SDValue value, SDLoc loc, EVT type)
	{
		let valueType = value.Type;
		Runtime.Assert(type.IsInteger && valueType.IsInteger && (type.IsVector == valueType.IsVector) && type.BitsLE(valueType), "wrong types for an extension");
		if (valueType == type)
			return value;
		return GetNode(ISD.AND, loc, valueType, value, GetConstant(APInt.LowBitsSet(valueType.ScalarBits, type.ScalarBits), loc, valueType));
	}
	public SDValue GetVPZeroExtendInReg(SDValue value, SDValue mask, SDValue length, SDLoc loc, EVT type)
	{
		let valueType = value.Type;
		if (valueType == type)
			return value;
		return GetNode(ISD.VP_AND, loc, valueType, value, GetConstant(APInt.LowBitsSet(valueType.ScalarBits, type.ScalarBits), loc, valueType), mask, length);
	}
	public SDValue GetPtrExtOrTrunc(SDValue value, SDLoc loc, EVT type) => GetZExtOrTrunc(value, loc, type);
	public SDValue GetPtrExtendInReg(SDValue value, SDLoc loc, EVT type) => GetZeroExtendInReg(value, loc, type);
	public SDValue GetVPZExtOrTrunc(SDLoc loc, EVT type, SDValue value, SDValue mask, SDValue length)
	{
		if (type.BitsGT(value.Type))
			return GetNode(ISD.VP_ZERO_EXTEND, loc, type, value, mask, length);
		if (type.BitsLT(value.Type))
			return GetNode(ISD.VP_TRUNCATE, loc, type, value, mask, length);
		return value;
	}
	public SDValue GetVPPtrExtOrTrunc(SDLoc loc, EVT type, SDValue value, SDValue mask, SDValue length) => GetVPZExtOrTrunc(loc, type, value, mask, length);

	public static int32 GetOpcodeExtend(int32 opcode)
	{
		switch (opcode)
		{
		case ISD.ANY_EXTEND, ISD.ANY_EXTEND_VECTOR_INREG: return ISD.ANY_EXTEND;
		case ISD.ZERO_EXTEND, ISD.ZERO_EXTEND_VECTOR_INREG: return ISD.ZERO_EXTEND;
		case ISD.SIGN_EXTEND, ISD.SIGN_EXTEND_VECTOR_INREG: return ISD.SIGN_EXTEND;
		default: Runtime.FatalError("not an extension");
		}
	}
	public static int32 GetOpcodeExtendVectorInReg(int32 opcode)
	{
		switch (opcode)
		{
		case ISD.ANY_EXTEND, ISD.ANY_EXTEND_VECTOR_INREG: return ISD.ANY_EXTEND_VECTOR_INREG;
		case ISD.ZERO_EXTEND, ISD.ZERO_EXTEND_VECTOR_INREG: return ISD.ZERO_EXTEND_VECTOR_INREG;
		case ISD.SIGN_EXTEND, ISD.SIGN_EXTEND_VECTOR_INREG: return ISD.SIGN_EXTEND_VECTOR_INREG;
		default: Runtime.FatalError("not an extension");
		}
	}

	public SDValue GetNegative(SDValue value, SDLoc loc, EVT type) => GetNode(ISD.SUB, loc, type, GetConstant(0, loc, type), value);
	/// The part of a register that an index names.
	public SDValue GetTargetExtractSubreg(int index, SDLoc loc, EVT type, SDValue value) =>
		.(GetMachineNode(TargetOpcode.EXTRACT_SUBREG, loc, type, value, GetTargetConstant((uint64)index, loc, MVT.i32)), 0);
	/// The value with another part.
	public SDValue GetTargetInsertSubreg(int index, SDLoc loc, EVT type, SDValue value, SDValue part) =>
		.(GetMachineNode(TargetOpcode.INSERT_SUBREG, loc, type, value, part, GetTargetConstant((uint64)index, loc, MVT.i32)), 0);
	public SDValue GetNot(SDLoc loc, SDValue value, EVT type) => GetNode(ISD.XOR, loc, type, value, GetAllOnesConstant(loc, type));
	/// Of a boolean as the target represents it.
	public SDValue GetLogicalNot(SDLoc loc, SDValue value, EVT type) => GetNode(ISD.XOR, loc, type, value, GetBoolConstant(true, loc, type, type));
	public SDValue GetVPLogicalNot(SDLoc loc, SDValue value, SDValue mask, SDValue length, EVT type) =>
		GetNode(ISD.VP_XOR, loc, type, value, GetBoolConstant(true, loc, type, type), mask, length);

	public SDValue GetBitcast(EVT type, SDValue value) => (type == value.Type) ? value : GetNode(ISD.BITCAST, value, type, value);
	public SDValue GetAddrSpaceCast(SDLoc loc, EVT type, SDValue pointer, int srcAddressSpace, int destAddressSpace)
	{
		SDValue[?] operands = .(pointer);
		return Intern(new:mAlloc AddrSpaceCastSDNode(loc, GetVTList(type), srcAddressSpace, destAddressSpace), operands, loc).Value();
	}
	public SDValue GetFreeze(SDValue value) => GetNode(ISD.FREEZE, value, value.Type, value);
	/// The amount as the target wants it for values of the type.
	public SDValue GetShiftAmountOperand(EVT type, SDValue amount)
	{
		let amountType = amount.Type;
		let wanted = mTLI.GetShiftAmountTy(type, mDataLayout);
		return ((amountType == wanted) || amountType.IsVector) ? amount : GetZExtOrTrunc(amount, amount, wanted);
	}

	public SDValue GetSetCC(SDLoc loc, EVT type, SDValue lhs, SDValue rhs, CondCode condition, SDValue chain = default, bool isSignaling = false, SDNodeFlags? flags = null)
	{
		Runtime.Assert((lhs.Type.IsVector == rhs.Type.IsVector) && (type.IsVector == lhs.Type.IsVector) && (condition != .SETCC_INVALID), "wrong types for a comparison");
		if (chain.IsValid)
		{
			SDValue[?] operands = .(chain, lhs, rhs, GetCondCode(condition));
			return GetNode(isSignaling ? ISD.STRICT_FSETCCS : ISD.STRICT_FSETCC, loc, GetVTList(type, MVT.Other), operands, flags);
		}
		return GetNode(ISD.SETCC, loc, type, lhs, rhs, GetCondCode(condition), flags);
	}
	public SDValue GetSetCCVP(SDLoc loc, EVT type, SDValue lhs, SDValue rhs, CondCode condition, SDValue mask, SDValue length) =>
		GetNode(ISD.VP_SETCC, loc, type, lhs, rhs, GetCondCode(condition), mask, length);
	public SDValue GetSelect(SDLoc loc, EVT type, SDValue condition, SDValue lhs, SDValue rhs, SDNodeFlags flags = .None) =>
		GetNode(condition.Type.IsVector ? ISD.VSELECT : ISD.SELECT, loc, type, condition, lhs, rhs, flags);
	public SDValue GetSelectCC(SDLoc loc, SDValue lhs, SDValue rhs, SDValue ifTrue, SDValue ifFalse, CondCode condition, SDNodeFlags flags = .None)
	{
		SDValue[?] operands = .(lhs, rhs, ifTrue, ifFalse, GetCondCode(condition));
		return GetNode(ISD.SELECT_CC, loc, ifTrue.Type, operands, flags);
	}
	public SDValue GetMergeValues(Span<SDValue> values, SDLoc loc)
	{
		if (values.Length == 1)
			return values[0];
		let types = scope List<EVT>();
		for (let value in values)
			types.Add(value.Type);
		return GetNode(ISD.MERGE_VALUES, loc, GetVTList(types), values);
	}

	// Vectors

	public SDValue GetBuildVector(EVT type, SDLoc loc, Span<SDValue> elements) => GetNode(ISD.BUILD_VECTOR, loc, type, elements);
	public SDValue GetSplatBuildVector(EVT type, SDLoc loc, SDValue element)
	{
		if (element.IsUndef)
			return GetNode(ISD.UNDEF, .(), type);
		let elements = scope List<SDValue>();
		for (int i < type.Count)
			elements.Add(element);
		return GetNode(ISD.BUILD_VECTOR, loc, type, elements);
	}
	public SDValue GetSplatVector(EVT type, SDLoc loc, SDValue element) => element.IsUndef ? GetNode(ISD.UNDEF, .(), type) : GetNode(ISD.SPLAT_VECTOR, loc, type, element);
	public SDValue GetSplat(EVT type, SDLoc loc, SDValue element) => type.IsScalableVector ? GetSplatVector(type, loc, element) : GetSplatBuildVector(type, loc, element);
	public SDValue GetExtractVectorElt(SDLoc loc, EVT type, SDValue vector, int index) => GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type, vector, GetVectorIdxConstant((uint64)index, loc));
	public SDValue GetInsertVectorElt(SDLoc loc, SDValue vector, SDValue element, int index) =>
		GetNode(ISD.INSERT_VECTOR_ELT, loc, vector.Type, vector, element, GetVectorIdxConstant((uint64)index, loc));
	public SDValue GetInsertSubvector(SDLoc loc, SDValue vector, SDValue part, int index) =>
		GetNode(ISD.INSERT_SUBVECTOR, loc, vector.Type, vector, part, GetVectorIdxConstant((uint64)index, loc));
	public SDValue GetExtractSubvector(SDLoc loc, EVT type, SDValue vector, int index) => GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, vector, GetVectorIdxConstant((uint64)index, loc));

	/// factor * vscale
	public SDValue GetVScale(SDLoc loc, EVT type, APInt factor)
	{
		if (factor.IsZero)
			return GetConstant(0, loc, type);
		if (let single = ValueTracking.GetVScaleRange(Source, 64).SingleElement)
			return GetConstant(factor * APInt(factor.Width, single.ZExtValue), loc, type);
		return GetNode(ISD.VSCALE, loc, type, GetConstant(factor, loc, type));
	}
	/// A count that is multiplied by vscale if isScalable is set.
	public SDValue GetElementCount(SDLoc loc, EVT type, int count, bool isScalable) => isScalable ? GetVScale(loc, type, APInt(type.Bits, (uint64)count)) :
		GetConstant((uint64)count, loc, type);
	/// Bytes or bits, like GetElementCount.
	public SDValue GetTypeSize(SDLoc loc, EVT type, int size, bool isScalable) => GetElementCount(loc, type, size, isScalable);
	/// How many bytes a value of storedType takes in memory.
	public SDValue GetStoreSize(SDLoc loc, EVT type, EVT storedType) => GetTypeSize(loc, type, storedType.StoreSize, storedType.IsScalableVector);
	public SDValue GetMaskFromElementCount(SDLoc loc, EVT dataType, int count, bool isScalable)
	{
		let indexType = mTLI.GetVectorIdxTy(mDataLayout);
		return GetNode(ISD.GET_ACTIVE_LANE_MASK, loc, mTLI.GetSetCCResultType(mDataLayout, dataType), GetConstant(0, loc, indexType), GetElementCount(loc, indexType, count, isScalable));
	}
	/// 0, step, 2 * step ...
	public SDValue GetStepVector(SDLoc loc, EVT type, APInt step)
	{
		if (type.IsScalableVector)
			return GetNode(ISD.STEP_VECTOR, loc, type, GetTargetConstant(step, loc, type.Scalar));
		let elements = scope List<SDValue>();
		for (int i < type.Count)
			elements.Add(GetConstant(step * APInt(step.Width, (uint64)i), loc, type.Scalar));
		return GetBuildVector(type, loc, elements);
	}
	public SDValue GetStepVector(SDLoc loc, EVT type) => GetStepVector(loc, type, APInt(type.ScalarBits, 1));

	/// The mask has an index into both vectors, or -1, for each element.
	public SDValue GetVectorShuffle(EVT type, SDLoc loc, SDValue lhs, SDValue rhs, Span<int32> mask)
	{
		var lhs, rhs;
		Runtime.Assert((type.Count == mask.Length) && (lhs.Type == type) && (rhs.Type == type), "wrong types for a shuffle");
		if (lhs.IsUndef && rhs.IsUndef)
			return GetUndef(type);
		let count = (int32)mask.Length;
		let newMask = scope List<int32>();
		for (let element in mask)
		{
			Runtime.Assert((element >= -1) && (element < count * 2), "a shuffle index is out of range");
			newMask.Add(element);
		}
		if (lhs == rhs)
		{
			rhs = GetUndef(type);
			for (var element in ref newMask)
			{
				if (element >= count)
					element -= count;
			}
		}
		mixin Commute()
		{
			Swap!(lhs, rhs);
			ShuffleVectorSDNode.CommuteMask(newMask);
		}
		if (lhs.IsUndef)
			Commute!();

		if (mTLI.HasVectorBlend)
		{
			// Taking elements of a splat from their own places makes blends of shuffles.
			mixin BlendSplat(SDValue vector, int32 offset)
			{
				if (let build = vector.mNode as BuildVectorSDNode)
				{
					let undefs = scope List<bool>();
					if (build.GetSplatValue(undefs).IsValid)
					{
						for (int32 i < count)
						{
							let from = newMask[i] - offset;
							if ((from < 0) || (from >= count))
								continue;
							if (undefs[from])
								newMask[i] = -1;
							else if (!undefs[i])
								newMask[i] = i + offset;
						}
					}
				}
			}
			BlendSplat!(lhs, 0);
			BlendSplat!(rhs, count);
		}

		bool allLeft = true, allRight = true;
		var rightUndef = rhs.IsUndef;
		for (var element in ref newMask)
		{
			if (element >= count)
			{
				if (rightUndef)
					element = -1;
				else
					allLeft = false;
			}
			else if (element >= 0)
				allRight = false;
		}
		if (allLeft && allRight)
			return GetUndef(type);
		if (allLeft && !rightUndef)
			rhs = GetUndef(type);
		if (allRight)
		{
			lhs = GetUndef(type);
			Commute!();
		}
		rightUndef = rhs.IsUndef;
		if (lhs.IsUndef && rightUndef)
			return GetUndef(type);

		bool isIdentity = true, allSame = true;
		for (int32 i < count)
		{
			isIdentity &= (newMask[i] < 0) || (newMask[i] == i);
			allSame &= newMask[i] == newMask[0];
		}
		if (isIdentity)
			return lhs;

		// Shuffling a splat gives the splat.
		if (rightUndef)
		{
			var vector = lhs;
			while (vector.Opcode == ISD.BITCAST)
				vector = vector[0];
			if (let build = vector.mNode as BuildVectorSDNode)
			{
				let undefs = scope List<bool>();
				let splat = build.GetSplatValue(undefs);
				if (splat.IsValid && splat.IsUndef)
					return GetUndef(type);
				let sameCount = vector.Type.Count == type.Count;
				if (splat.IsValid && !undefs.Contains(true) && (sameCount || SDPattern.IsNullConstant(splat)))
					return lhs;
				if (allSame && sameCount)
				{
					let buildType = build.GetType(0);
					let result = GetSplatBuildVector(buildType, loc, build[newMask[0]]);
					return (buildType == type) ? result : GetNode(ISD.BITCAST, loc, type, result);
				}
			}
		}

		let maskCopy = new:mAlloc int32[count]*;
		newMask.CopyTo(.(maskCopy, count));
		SDValue[?] operands = .(lhs, rhs);
		return Intern(new:mAlloc ShuffleVectorSDNode(GetVTList(type), loc, maskCopy), operands, loc).Value();
	}

	public SDValue GetCommutedVectorShuffle(ShuffleVectorSDNode shuffle)
	{
		let mask = scope List<int32>();
		mask.AddRange(shuffle.Mask);
		ShuffleVectorSDNode.CommuteMask(mask);
		return GetVectorShuffle(shuffle.GetType(0), shuffle, shuffle[1], shuffle[0], mask);
	}

	// The stack

	/// Of a vector that is split, the alignment of its parts may be enough.
	public uint64 GetReducedAlign(EVT type, bool useABI)
	{
		uint64 Align(EVT type) => useABI ? mDataLayout.ABIAlign(type.GetType(mContext)) : mDataLayout.PreferredAlign(type.GetType(mContext));
		var result = Align(type);
		if (mTLI.IsTypeLegal(type) || !type.IsVector)
			return result;
		let stackAlign = mDataLayout.mStackAlign;
		if (result > stackAlign)
		{
			mTLI.GetVectorTypeBreakdown(type, let intermediate, ?, ?);
			result = Math.Min(result, Align(intermediate));
			if (!mMF.mFrame.mIsStackRealignable)
				result = Math.Min(result, stackAlign);
		}
		return result;
	}
	public SDValue CreateStackTemporary(int size, uint64 alignment)
	{
		let index = mMF.mFrame.CreateObject(size, alignment);
		return GetFrameIndex(index, mTLI.GetFrameIndexTy(mDataLayout));
	}
	public SDValue CreateStackTemporary(EVT type, uint64 minAlign = 1)
	{
		Runtime.Assert(!type.IsScalableVector, "scalable objects on the stack are not supported yet");
		return CreateStackTemporary(type.StoreSize, Math.Max(mDataLayout.PreferredAlign(type.GetType(mContext)), minAlign));
	}
	/// Large enough for either type.
	public SDValue CreateStackTemporary(EVT a, EVT b)
	{
		Runtime.Assert(!a.IsScalableVector && !b.IsScalableVector, "scalable objects on the stack are not supported yet");
		return CreateStackTemporary(Math.Max(a.StoreSize, b.StoreSize), Math.Max(mDataLayout.PreferredAlign(a.GetType(mContext)), mDataLayout.PreferredAlign(b.GetType(mContext))));
	}

	public SDValue ExpandVAArg(SDNode node)
	{
		let loc = SDLoc(node);
		let source = ((SrcValueSDNode)node[2].mNode).mValue;
		let type = node.GetType(0);
		let alignment = node.GetConstantOperand(3);
		let pointer = node[1];
		let listLoad = GetLoad(mTLI.GetPointerTy(mDataLayout), loc, node[0], pointer, .(source));
		var list = listLoad;
		let listType = list.Type;
		if (alignment > mTLI.mMinStackArgumentAlignment)
		{
			list = GetNode(ISD.ADD, loc, listType, list, GetConstant(alignment - 1, loc, listType));
			list = GetNode(ISD.AND, loc, listType, list, GetSignedConstant(-(int64)alignment, loc, listType));
		}
		let next = GetNode(ISD.ADD, loc, listType, list, GetConstant(mDataLayout.AllocSize(type.GetType(mContext)), loc, listType));
		let store = GetStore(listLoad.GetValue(1), loc, next, pointer, .(source));
		return GetLoad(type, loc, store, list, .());
	}
	public SDValue ExpandVACopy(SDNode node)
	{
		let loc = SDLoc(node);
		let load = GetLoad(mTLI.GetPointerTy(mDataLayout), loc, node[0], node[2], .(((SrcValueSDNode)node[4].mNode).mValue));
		return GetStore(load.GetValue(1), loc, load, node[1], .(((SrcValueSDNode)node[3].mNode).mValue));
	}

	// Memory. An alignment of 0 stands for that of the type.

	MachinePointerInfo InferPointerInfo(MachinePointerInfo info, SDValue pointer, int64 offset = 0)
	{
		if (!info.IsUnknown)
			return info;
		if (let frame = pointer.mNode as FrameIndexSDNode)
			return .FixedStack(mMF, frame.mIndex, offset);
		if (pointer.Opcode != ISD.ADD)
			return info;
		let frame = pointer[0].mNode as FrameIndexSDNode;
		let added = pointer[1].mNode as ConstantSDNode;
		if ((frame == null) || (added == null))
			return info;
		return .FixedStack(mMF, frame.mIndex, offset + added.SExtValue);
	}
	MachinePointerInfo InferPointerInfo(MachinePointerInfo info, SDValue pointer, SDValue offset)
	{
		if (let constant = offset.mNode as ConstantSDNode)
			return InferPointerInfo(info, pointer, constant.SExtValue);
		return offset.IsUndef ? InferPointerInfo(info, pointer) : info;
	}
	MachineMemOperand MakeMemOperand(MachinePointerInfo info, MachineMemOperand.Flags flags, EVT type, uint64 alignment, AAMDNodes aaInfo, MDNode ranges = null) =>
		mMF.CreateMemOperand(info, flags, MachineMemOperand.TypeOf(.Precise((.)type.StoreSize, type.IsScalableVector)), (alignment != 0) ? alignment : GetEVTAlign(type), aaInfo, ranges);

	static void CheckChain(SDValue chain) => Runtime.Assert(chain.Type == .Other, "the chain has a wrong type");
	static void CheckExtension(EVT type, EVT memoryVT) => Runtime.Assert(memoryVT.Scalar.BitsLT(type.Scalar) && (type.IsInteger == memoryVT.IsInteger) &&
		(type.IsVector == memoryVT.IsVector) && (type.Count == memoryVT.Count), "wrong types for a load that extends or a store that truncates");

	public SDValue GetLoad(MemIndexedMode mode, LoadExtType extType, EVT type, SDLoc loc, SDValue chain, SDValue pointer, SDValue offset, MachinePointerInfo info, EVT memoryVT,
		uint64 alignment = 0, MachineMemOperand.Flags flags = .None, AAMDNodes aaInfo = default, MDNode ranges = null)
	{
		CheckChain(chain);
		return GetLoad(mode, extType, type, loc, chain, pointer, offset, memoryVT,
			MakeMemOperand(InferPointerInfo(info, pointer, offset), flags | .Load, memoryVT, alignment, aaInfo, ranges));
	}
	public SDValue GetLoad(MemIndexedMode mode, LoadExtType extType, EVT type, SDLoc loc, SDValue chain, SDValue pointer, SDValue offset, EVT memoryVT, MachineMemOperand mmo)
	{
		let isIndexed = mode != .Unindexed;
		Runtime.Assert(isIndexed || offset.IsUndef, "an unindexed load has no offset");
		if (type != memoryVT)
		{
			Runtime.Assert(extType != .NonExtLoad, "a load that does not extend must have the type of the memory");
			CheckExtension(type, memoryVT);
		}
		SDValue[?] operands = .(chain, pointer, offset);
		let types = isIndexed ? GetVTList(type, pointer.Type, MVT.Other) : GetVTList(type, MVT.Other);
		return Intern(new:mAlloc LoadSDNode(loc, types, mode, (type == memoryVT) ? .NonExtLoad : extType, memoryVT, mmo), operands, loc).Value();
	}
	public SDValue GetLoad(EVT type, SDLoc loc, SDValue chain, SDValue pointer, MachinePointerInfo info, uint64 alignment = 0, MachineMemOperand.Flags flags = .None,
		AAMDNodes aaInfo = default, MDNode ranges = null) =>
		GetLoad(.Unindexed, .NonExtLoad, type, loc, chain, pointer, GetUndef(pointer.Type), info, type, alignment, flags, aaInfo, ranges);
	public SDValue GetLoad(EVT type, SDLoc loc, SDValue chain, SDValue pointer, MachineMemOperand mmo) =>
		GetLoad(.Unindexed, .NonExtLoad, type, loc, chain, pointer, GetUndef(pointer.Type), type, mmo);
	public SDValue GetExtLoad(LoadExtType extType, SDLoc loc, EVT type, SDValue chain, SDValue pointer, MachinePointerInfo info, EVT memoryVT, uint64 alignment = 0,
		MachineMemOperand.Flags flags = .None, AAMDNodes aaInfo = default) =>
		GetLoad(.Unindexed, extType, type, loc, chain, pointer, GetUndef(pointer.Type), info, memoryVT, alignment, flags, aaInfo);
	public SDValue GetExtLoad(LoadExtType extType, SDLoc loc, EVT type, SDValue chain, SDValue pointer, EVT memoryVT, MachineMemOperand mmo) =>
		GetLoad(.Unindexed, extType, type, loc, chain, pointer, GetUndef(pointer.Type), memoryVT, mmo);
	public SDValue GetIndexedLoad(SDValue original, SDLoc loc, SDValue basePointer, SDValue offset, MemIndexedMode mode)
	{
		let load = (LoadSDNode)original.mNode;
		Runtime.Assert(load.Offset.IsUndef, "the load is indexed already");
		// What holds for the address before may not hold for the new one.
		return GetLoad(mode, load.ExtensionType, original.Type, loc, load.Chain, basePointer, offset, load.PointerInfo, load.mMemoryVT, load.Align,
			load.mMMO.mFlags & ~(.Invariant | .Dereferenceable), load.AAInfo);
	}

	public SDValue GetStore(SDValue chain, SDLoc loc, SDValue value, SDValue pointer, MachinePointerInfo info, uint64 alignment = 0, MachineMemOperand.Flags flags = .None,
		AAMDNodes aaInfo = default)
	{
		CheckChain(chain);
		return GetStore(chain, loc, value, pointer, MakeMemOperand(InferPointerInfo(info, pointer), flags | .Store, value.Type, alignment, aaInfo));
	}
	public SDValue GetStore(SDValue chain, SDLoc loc, SDValue value, SDValue pointer, MachineMemOperand mmo) =>
		GetStore(chain, loc, value, pointer, GetUndef(pointer.Type), value.Type, mmo, .Unindexed);
	public SDValue GetStore(SDValue chain, SDLoc loc, SDValue value, SDValue pointer, SDValue offset, EVT memoryVT, MachineMemOperand mmo, MemIndexedMode mode, bool isTruncating = false)
	{
		CheckChain(chain);
		let isIndexed = mode != .Unindexed;
		Runtime.Assert(isIndexed || offset.IsUndef, "an unindexed store has no offset");
		let sameType = value.Type == memoryVT;
		if (!sameType)
		{
			Runtime.Assert(isTruncating, "a store that does not truncate must have the type of the memory");
			CheckExtension(value.Type, memoryVT);
		}
		SDValue[?] operands = .(chain, value, pointer, offset);
		let types = isIndexed ? GetVTList(pointer.Type, MVT.Other) : GetVTList(MVT.Other);
		return Intern(new:mAlloc StoreSDNode(loc, types, mode, !sameType && isTruncating, memoryVT, mmo), operands, loc).Value();
	}
	public SDValue GetTruncStore(SDValue chain, SDLoc loc, SDValue value, SDValue pointer, MachinePointerInfo info, EVT memoryVT, uint64 alignment = 0,
		MachineMemOperand.Flags flags = .None, AAMDNodes aaInfo = default) =>
		GetTruncStore(chain, loc, value, pointer, memoryVT, MakeMemOperand(InferPointerInfo(info, pointer), flags | .Store, memoryVT, alignment, aaInfo));
	public SDValue GetTruncStore(SDValue chain, SDLoc loc, SDValue value, SDValue pointer, EVT memoryVT, MachineMemOperand mmo) =>
		GetStore(chain, loc, value, pointer, GetUndef(pointer.Type), memoryVT, mmo, .Unindexed, true);
	public SDValue GetIndexedStore(SDValue original, SDLoc loc, SDValue basePointer, SDValue offset, MemIndexedMode mode)
	{
		let store = (StoreSDNode)original.mNode;
		Runtime.Assert(store.Offset.IsUndef, "the store is indexed already");
		return GetStore(store.Chain, loc, store.Val, basePointer, offset, store.mMemoryVT, store.mMMO, mode, store.IsTruncatingStore);
	}

	public SDValue GetAtomic(int32 opcode, SDLoc loc, EVT memoryVT, SDVTList types, Span<SDValue> operands, MachineMemOperand mmo, LoadExtType extType = .NonExtLoad) =>
		Intern(new:mAlloc AtomicSDNode(opcode, loc, types, memoryVT, mmo, extType), operands, loc).Value();
	/// Read-modify-write and stores.
	public SDValue GetAtomic(int32 opcode, SDLoc loc, EVT memoryVT, SDValue chain, SDValue pointer, SDValue value, MachineMemOperand mmo)
	{
		SDValue[?] operands = .(chain, pointer, value);
		return GetAtomic(opcode, loc, memoryVT, (opcode == ISD.ATOMIC_STORE) ? GetVTList(MVT.Other) : GetVTList(value.Type, MVT.Other), operands, mmo);
	}
	public SDValue GetAtomicCmpSwap(int32 opcode, SDLoc loc, EVT memoryVT, SDVTList types, SDValue chain, SDValue pointer, SDValue expected, SDValue desired, MachineMemOperand mmo)
	{
		SDValue[?] operands = .(chain, pointer, expected, desired);
		return GetAtomic(opcode, loc, memoryVT, types, operands, mmo);
	}
	public SDValue GetAtomicLoad(LoadExtType extType, SDLoc loc, EVT memoryVT, EVT type, SDValue chain, SDValue pointer, MachineMemOperand mmo)
	{
		SDValue[?] operands = .(chain, pointer);
		return GetAtomic(ISD.ATOMIC_LOAD, loc, memoryVT, GetVTList(type, MVT.Other), operands, mmo, extType);
	}

	/// An alignment of 0 stands for the usual one of the type.
	public SDValue GetMemIntrinsicNode(int32 opcode, SDLoc loc, SDVTList types, Span<SDValue> operands, EVT memoryVT, MachinePointerInfo info, uint64 alignment,
		MachineMemOperand.Flags flags = .Load | .Store, LocationSize? size = null, AAMDNodes aaInfo = default) =>
		GetMemIntrinsicNode(opcode, loc, types, operands, memoryVT, mMF.CreateMemOperand(info, flags, MachineMemOperand.TypeOf(size ?? LocationSize.Precise((.)memoryVT.StoreSize, memoryVT.IsScalableVector)),
			(alignment != 0) ? alignment : GetEVTAlign(memoryVT), aaInfo));
	public SDValue GetMemIntrinsicNode(int32 opcode, SDLoc loc, SDVTList types, Span<SDValue> operands, EVT memoryVT, MachineMemOperand mmo) =>
		Intern(new:mAlloc MemIntrinsicSDNode(opcode, loc, types, memoryVT, mmo), operands, loc).Value();

	public SDValue GetLifetimeNode(bool isStart, SDLoc loc, SDValue chain, int frameIndex)
	{
		SDValue[?] operands = .(chain, GetFrameIndex(frameIndex, mTLI.GetFrameIndexTy(mDataLayout), true));
		return Intern(new:mAlloc LifetimeSDNode(isStart ? ISD.LIFETIME_START : ISD.LIFETIME_END, loc, GetVTList(MVT.Other)), operands, loc).Value();
	}
	public SDValue GetPseudoProbeNode(SDLoc loc, SDValue chain, uint64 guid, uint64 index, uint32 attributes)
	{
		SDValue[?] operands = .(chain);
		return Intern(new:mAlloc PseudoProbeSDNode(loc, GetVTList(MVT.Other), guid, index, attributes), operands, loc).Value();
	}

	public SDValue GetMaskedLoad(EVT type, SDLoc loc, SDValue chain, SDValue basePointer, SDValue offset, SDValue mask, SDValue passThru, EVT memoryVT, MachineMemOperand mmo,
		MemIndexedMode mode, LoadExtType extType, bool isExpanding = false)
	{
		let isIndexed = mode != .Unindexed;
		Runtime.Assert(isIndexed || offset.IsUndef, "an unindexed load has no offset");
		SDValue[?] operands = .(chain, basePointer, offset, mask, passThru);
		let types = isIndexed ? GetVTList(type, basePointer.Type, MVT.Other) : GetVTList(type, MVT.Other);
		return Intern(new:mAlloc MaskedLoadSDNode(loc, types, mode, extType, isExpanding, memoryVT, mmo), operands, loc).Value();
	}
	public SDValue GetIndexedMaskedLoad(SDValue original, SDLoc loc, SDValue basePointer, SDValue offset, MemIndexedMode mode)
	{
		let load = (MaskedLoadSDNode)original.mNode;
		Runtime.Assert(load.Offset.IsUndef, "the load is indexed already");
		return GetMaskedLoad(original.Type, loc, load.Chain, basePointer, offset, load.Mask, load.PassThru, load.mMemoryVT, load.mMMO, mode, load.ExtensionType, load.IsExpandingLoad);
	}
	public SDValue GetMaskedStore(SDValue chain, SDLoc loc, SDValue value, SDValue basePointer, SDValue offset, SDValue mask, EVT memoryVT, MachineMemOperand mmo,
		MemIndexedMode mode, bool isTruncating = false, bool isCompressing = false)
	{
		CheckChain(chain);
		let isIndexed = mode != .Unindexed;
		Runtime.Assert(isIndexed || offset.IsUndef, "an unindexed store has no offset");
		SDValue[?] operands = .(chain, value, basePointer, offset, mask);
		let types = isIndexed ? GetVTList(basePointer.Type, MVT.Other) : GetVTList(MVT.Other);
		return Intern(new:mAlloc MaskedStoreSDNode(loc, types, mode, isTruncating, isCompressing, memoryVT, mmo), operands, loc).Value();
	}
	public SDValue GetIndexedMaskedStore(SDValue original, SDLoc loc, SDValue basePointer, SDValue offset, MemIndexedMode mode)
	{
		let store = (MaskedStoreSDNode)original.mNode;
		Runtime.Assert(store.Offset.IsUndef, "the store is indexed already");
		return GetMaskedStore(store.Chain, loc, store.Val, basePointer, offset, store.Mask, store.mMemoryVT, store.mMMO, mode, store.IsTruncatingStore, store.IsCompressingStore);
	}
	public SDValue GetMaskedGather(SDVTList types, EVT memoryVT, SDLoc loc, Span<SDValue> operands, MachineMemOperand mmo, MemIndexType indexType, LoadExtType extType) =>
		Intern(new:mAlloc MaskedGatherSDNode(loc, types, memoryVT, mmo, indexType, extType), operands, loc).Value();
	public SDValue GetMaskedScatter(SDVTList types, EVT memoryVT, SDLoc loc, Span<SDValue> operands, MachineMemOperand mmo, MemIndexType indexType, bool isTruncating = false) =>
		Intern(new:mAlloc MaskedScatterSDNode(loc, types, memoryVT, mmo, indexType, isTruncating), operands, loc).Value();
	public SDValue GetMaskedHistogram(SDVTList types, EVT memoryVT, SDLoc loc, Span<SDValue> operands, MachineMemOperand mmo, MemIndexType indexType) =>
		Intern(new:mAlloc MaskedHistogramSDNode(loc, types, memoryVT, mmo, indexType), operands, loc).Value();

	public SDValue GetVAArg(EVT type, SDLoc loc, SDValue chain, SDValue pointer, SDValue source, int alignment)
	{
		SDValue[?] operands = .(chain, pointer, source, GetTargetConstant((uint64)alignment, loc, MVT.i32));
		return GetNode(ISD.VAARG, loc, GetVTList(type, MVT.Other), operands);
	}

	// Vector predication

	public SDValue GetLoadVP(EVT type, SDLoc loc, SDValue chain, SDValue pointer, SDValue mask, SDValue length, MachineMemOperand mmo, bool isExpanding = false) =>
		GetLoadVP(.Unindexed, .NonExtLoad, type, loc, chain, pointer, GetUndef(pointer.Type), mask, length, type, mmo, isExpanding);
	public SDValue GetExtLoadVP(LoadExtType extType, SDLoc loc, EVT type, SDValue chain, SDValue pointer, SDValue mask, SDValue length, EVT memoryVT, MachineMemOperand mmo,
		bool isExpanding = false) => GetLoadVP(.Unindexed, extType, type, loc, chain, pointer, GetUndef(pointer.Type), mask, length, memoryVT, mmo, isExpanding);
	public SDValue GetTruncStoreVP(SDValue chain, SDLoc loc, SDValue value, SDValue pointer, SDValue mask, SDValue length, EVT memoryVT, MachineMemOperand mmo,
		bool isCompressing = false) =>
		GetStoreVP(chain, loc, value, pointer, GetUndef(pointer.Type), mask, length, memoryVT, mmo, .Unindexed, value.Type != memoryVT, isCompressing);

	public SDValue GetLoadVP(MemIndexedMode mode, LoadExtType extType, EVT type, SDLoc loc, SDValue chain, SDValue pointer, SDValue offset, SDValue mask, SDValue length,
		EVT memoryVT, MachineMemOperand mmo, bool isExpanding = false)
	{
		SDValue[?] operands = .(chain, pointer, offset, mask, length);
		let types = (mode != .Unindexed) ? GetVTList(type, pointer.Type, MVT.Other) : GetVTList(type, MVT.Other);
		return Intern(new:mAlloc VPLoadStoreSDNode(ISD.VP_LOAD, loc, types, mode, extType, isExpanding, memoryVT, mmo), operands, loc).Value();
	}
	public SDValue GetStoreVP(SDValue chain, SDLoc loc, SDValue value, SDValue pointer, SDValue offset, SDValue mask, SDValue length, EVT memoryVT, MachineMemOperand mmo,
		MemIndexedMode mode, bool isTruncating = false, bool isCompressing = false)
	{
		CheckChain(chain);
		SDValue[?] operands = .(chain, value, pointer, offset, mask, length);
		let types = (mode != .Unindexed) ? GetVTList(pointer.Type, MVT.Other) : GetVTList(MVT.Other);
		return Intern(new:mAlloc VPLoadStoreSDNode(ISD.VP_STORE, loc, types, mode, isTruncating, isCompressing, memoryVT, mmo), operands, loc).Value();
	}
	public SDValue GetStridedLoadVP(MemIndexedMode mode, LoadExtType extType, EVT type, SDLoc loc, SDValue chain, SDValue pointer, SDValue offset, SDValue stride, SDValue mask,
		SDValue length, EVT memoryVT, MachineMemOperand mmo, bool isExpanding = false)
	{
		SDValue[?] operands = .(chain, pointer, offset, stride, mask, length);
		let types = (mode != .Unindexed) ? GetVTList(type, pointer.Type, MVT.Other) : GetVTList(type, MVT.Other);
		return Intern(new:mAlloc VPLoadStoreSDNode(ISD.EXPERIMENTAL_VP_STRIDED_LOAD, loc, types, mode, extType, isExpanding, memoryVT, mmo), operands, loc).Value();
	}
	public SDValue GetStridedStoreVP(SDValue chain, SDLoc loc, SDValue value, SDValue pointer, SDValue offset, SDValue stride, SDValue mask, SDValue length, EVT memoryVT,
		MachineMemOperand mmo, MemIndexedMode mode, bool isTruncating = false, bool isCompressing = false)
	{
		CheckChain(chain);
		SDValue[?] operands = .(chain, value, pointer, offset, stride, mask, length);
		let types = (mode != .Unindexed) ? GetVTList(pointer.Type, MVT.Other) : GetVTList(MVT.Other);
		return Intern(new:mAlloc VPLoadStoreSDNode(ISD.EXPERIMENTAL_VP_STRIDED_STORE, loc, types, mode, isTruncating, isCompressing, memoryVT, mmo), operands, loc).Value();
	}
	public SDValue GetLoadFFVP(EVT type, SDLoc loc, SDValue chain, SDValue pointer, SDValue mask, SDValue length, MachineMemOperand mmo)
	{
		SDValue[?] operands = .(chain, pointer, mask, length);
		return Intern(new:mAlloc VPLoadFFSDNode(loc, GetVTList(type, length.Type, MVT.Other), type, mmo), operands, loc).Value();
	}
	public SDValue GetGatherVP(SDVTList types, EVT memoryVT, SDLoc loc, Span<SDValue> operands, MachineMemOperand mmo, MemIndexType indexType) =>
		Intern(new:mAlloc VPGatherScatterSDNode(ISD.VP_GATHER, loc, types, memoryVT, mmo, indexType), operands, loc).Value();
	public SDValue GetScatterVP(SDVTList types, EVT memoryVT, SDLoc loc, Span<SDValue> operands, MachineMemOperand mmo, MemIndexType indexType) =>
		Intern(new:mAlloc VPGatherScatterSDNode(ISD.VP_SCATTER, loc, types, memoryVT, mmo, indexType), operands, loc).Value();

	SDValue GetFPStateAccess(int32 opcode, SDValue chain, SDLoc loc, SDValue pointer, EVT memoryVT, MachineMemOperand mmo)
	{
		CheckChain(chain);
		SDValue[?] operands = .(chain, pointer);
		return Intern(new:mAlloc FPStateAccessSDNode(opcode, loc, GetVTList(MVT.Other), memoryVT, mmo), operands, loc).Value();
	}
	public SDValue GetGetFPEnv(SDValue chain, SDLoc loc, SDValue pointer, EVT memoryVT, MachineMemOperand mmo) => GetFPStateAccess(ISD.GET_FPENV_MEM, chain, loc, pointer, memoryVT, mmo);
	public SDValue GetSetFPEnv(SDValue chain, SDLoc loc, SDValue pointer, EVT memoryVT, MachineMemOperand mmo) => GetFPStateAccess(ISD.SET_FPENV_MEM, chain, loc, pointer, memoryVT, mmo);
}
