// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/IRBuilder.h and llvm/lib/IR/IRBuilder.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.IR;

/// Fast-math flags for a new instruction: those given, those of an instruction, or none, which stands for those of the builder.
struct FMFSource
{
	public InstFlags? mFlags;

	public this() { mFlags = null; }
	public this(InstFlags flags) { mFlags = flags & .FastMath; }
	public this(Instruction source) { mFlags = (source != null) ? source.mFlags & .FastMath : null; }

	public static implicit operator Self(InstFlags flags) => .(flags);
	public static implicit operator Self(Instruction source) => .(source);

	public InstFlags Get(InstFlags defaults) => mFlags ?? defaults;

	/// The flags that both operations have.
	public static Self Intersect(Value a, Value b) => .(((Instruction)a).mFlags & ((Instruction)b).mFlags);
}

/// The names of upstream's builder, for code ported from there.
extension FoldingBuilder
{
	InstFlags FlagsFor(Instruction inst, FMFSource source) => InstCast.IsFPMathOperator(inst) ? source.Get(mFastMath) : .None;

	// Integer arithmetic

	public Value CreateAdd(Value a, Value b, StringView name = default, bool nuw = false, bool nsw = false) =>
		Binary(.Add, a, b, name, (nuw ? .NUW : .None) | (nsw ? .NSW : .None));
	public Value CreateAdd(Value a, APInt b, StringView name = default, bool nuw = false, bool nsw = false) => CreateAdd(a, ConstantInt.Get(a.mType, b), name, nuw, nsw);
	public Value CreateNSWAdd(Value a, Value b, StringView name = default) => CreateAdd(a, b, name, false, true);
	public Value CreateNUWAdd(Value a, Value b, StringView name = default) => CreateAdd(a, b, name, true, false);
	public Value CreateSub(Value a, Value b, StringView name = default, bool nuw = false, bool nsw = false) =>
		Binary(.Sub, a, b, name, (nuw ? .NUW : .None) | (nsw ? .NSW : .None));
	public Value CreateSub(Value a, APInt b, StringView name = default, bool nuw = false, bool nsw = false) => CreateSub(a, ConstantInt.Get(a.mType, b), name, nuw, nsw);
	public Value CreateNSWSub(Value a, Value b, StringView name = default) => CreateSub(a, b, name, false, true);
	public Value CreateNUWSub(Value a, Value b, StringView name = default) => CreateSub(a, b, name, true, false);
	public Value CreateMul(Value a, Value b, StringView name = default, bool nuw = false, bool nsw = false) =>
		Binary(.Mul, a, b, name, (nuw ? .NUW : .None) | (nsw ? .NSW : .None));
	public Value CreateMul(Value a, APInt b, StringView name = default, bool nuw = false, bool nsw = false) => CreateMul(a, ConstantInt.Get(a.mType, b), name, nuw, nsw);
	public Value CreateNSWMul(Value a, Value b, StringView name = default) => CreateMul(a, b, name, false, true);
	public Value CreateNUWMul(Value a, Value b, StringView name = default) => CreateMul(a, b, name, true, false);
	public Value CreateShl(Value a, Value b, StringView name = default, bool nuw = false, bool nsw = false) =>
		Binary(.Shl, a, b, name, (nuw ? .NUW : .None) | (nsw ? .NSW : .None));
	public Value CreateShl(Value a, APInt b, StringView name = default, bool nuw = false, bool nsw = false) => CreateShl(a, ConstantInt.Get(a.mType, b), name, nuw, nsw);
	public Value CreateNSWShl(Value a, Value b, StringView name = default) => CreateShl(a, b, name, false, true);
	public Value CreateNUWShl(Value a, Value b, StringView name = default) => CreateShl(a, b, name, true, false);
	public Value CreateShl(Value a, uint64 b, StringView name = default, bool nuw = false, bool nsw = false) => CreateShl(a, mContext.GetInt(a.mType, b), name, nuw, nsw);
	public Value CreateLShr(Value a, Value b, StringView name = default, bool isExact = false) => Binary(.LShr, a, b, name, isExact ? .Exact : .None);
	public Value CreateLShr(Value a, APInt b, StringView name = default, bool isExact = false) => CreateLShr(a, ConstantInt.Get(a.mType, b), name, isExact);
	public Value CreateLShr(Value a, uint64 b, StringView name = default, bool isExact = false) => CreateLShr(a, mContext.GetInt(a.mType, b), name, isExact);
	public Value CreateAShr(Value a, Value b, StringView name = default, bool isExact = false) => Binary(.AShr, a, b, name, isExact ? .Exact : .None);
	public Value CreateAShr(Value a, APInt b, StringView name = default, bool isExact = false) => CreateAShr(a, ConstantInt.Get(a.mType, b), name, isExact);
	public Value CreateAShr(Value a, uint64 b, StringView name = default, bool isExact = false) => CreateAShr(a, mContext.GetInt(a.mType, b), name, isExact);
	public Value CreateUDiv(Value a, Value b, StringView name = default, bool isExact = false) => Binary(.UDiv, a, b, name, isExact ? .Exact : .None);
	public Value CreateUDiv(Value a, APInt b, StringView name = default, bool isExact = false) => CreateUDiv(a, ConstantInt.Get(a.mType, b), name, isExact);
	public Value CreateUDiv(Value a, uint64 b, StringView name = default, bool isExact = false) => CreateUDiv(a, mContext.GetInt(a.mType, b), name, isExact);
	public Value CreateSDiv(Value a, Value b, StringView name = default, bool isExact = false) => Binary(.SDiv, a, b, name, isExact ? .Exact : .None);
	public Value CreateSDiv(Value a, APInt b, StringView name = default, bool isExact = false) => CreateSDiv(a, ConstantInt.Get(a.mType, b), name, isExact);
	public Value CreateSDiv(Value a, uint64 b, StringView name = default, bool isExact = false) => CreateSDiv(a, mContext.GetInt(a.mType, b), name, isExact);
	public Value CreateURem(Value a, Value b, StringView name = default) => Binary(.URem, a, b, name);
	public Value CreateSRem(Value a, Value b, StringView name = default) => Binary(.SRem, a, b, name);
	public Value CreateAnd(Value a, Value b, StringView name = default) => Binary(.And, a, b, name);
	public Value CreateAnd(Value a, APInt b, StringView name = default) => Binary(.And, a, ConstantInt.Get(a.mType, b), name);
	public Value CreateAnd(Value a, uint64 b, StringView name = default) => Binary(.And, a, mContext.GetInt(a.mType, b), name);
	public Value CreateOr(Value a, Value b, StringView name = default, bool isDisjoint = false) => Binary(.Or, a, b, name, isDisjoint ? .Disjoint : .None);
	public Value CreateOr(Value a, APInt b, StringView name = default) => Binary(.Or, a, ConstantInt.Get(a.mType, b), name);
	public Value CreateOr(Value a, uint64 b, StringView name = default) => Binary(.Or, a, mContext.GetInt(a.mType, b), name);
	public Value CreateXor(Value a, Value b, StringView name = default) => Binary(.Xor, a, b, name);
	public Value CreateXor(Value a, APInt b, StringView name = default) => Binary(.Xor, a, ConstantInt.Get(a.mType, b), name);
	public Value CreateXor(Value a, uint64 b, StringView name = default) => Binary(.Xor, a, mContext.GetInt(a.mType, b), name);
	public Value CreateNot(Value value, StringView name = default) => Binary(.Xor, value, Constant.AllOnesValue(value.mType), name);
	public Value CreateNeg(Value value, StringView name = default, bool nsw = false) => CreateSub(Constant.NullValue(value.mType), value, name, false, nsw);
	public Value CreateNSWNeg(Value value, StringView name = default) => CreateNeg(value, name, true);

	public Value CreateAnd(Span<Value> values)
	{
		var result = values[0];
		for (int i = 1; i < values.Length; i++)
			result = CreateAnd(result, values[i]);
		return result;
	}

	public Value CreateOr(Span<Value> values)
	{
		var result = values[0];
		for (int i = 1; i < values.Length; i++)
			result = CreateOr(result, values[i]);
		return result;
	}

	public Value CreateBinOp(Opcode opcode, Value a, Value b, StringView name = default) => CreateBinOpFMF(opcode, a, b, .(), name);

	public Value CreateBinOpFMF(Opcode opcode, Value a, Value b, FMFSource source, StringView name = default) =>
		Binary(opcode, a, b, name, a.mType.IsFPOrFPVector ? source.Get(mFastMath) : .None);

	public Value CreateNoWrapBinOp(Opcode opcode, Value a, Value b, StringView name, bool nuw, bool nsw) =>
		Binary(opcode, a, b, name, (nuw ? .NUW : .None) | (nsw ? .NSW : .None));

	/// One or two operands.
	public Value CreateNAryOp(Opcode opcode, Span<Value> operands, StringView name = default) =>
		(operands.Length == 2) ? CreateBinOp(opcode, operands[0], operands[1], name) : CreateUnOp(opcode, operands[0], name);

	// A select instead of the instruction keeps poison in the second operand from mattering when the first decides.

	public Value CreateLogicalAnd(Value a, Value b, StringView name = default, Instruction metadataFrom = null) =>
		CreateSelect(a, b, Constant.NullValue(b.mType), name, metadataFrom);
	public Value CreateLogicalOr(Value a, Value b, StringView name = default, Instruction metadataFrom = null) =>
		CreateSelect(a, Constant.AllOnesValue(b.mType), b, name, metadataFrom);
	public Value CreateLogicalOp(Opcode opcode, Value a, Value b, StringView name = default) =>
		(opcode == .And) ? CreateLogicalAnd(a, b, name) : CreateLogicalOr(a, b, name);

	public Value CreateLogicalOr(Span<Value> values)
	{
		var result = values[0];
		for (int i = 1; i < values.Length; i++)
			result = CreateLogicalOr(result, values[i]);
		return result;
	}

	// Floating point

	public Value CreateFAdd(Value a, Value b, StringView name = default) => CreateBinOpFMF(.FAdd, a, b, .(), name);
	public Value CreateFAddFMF(Value a, Value b, FMFSource source, StringView name = default) => CreateBinOpFMF(.FAdd, a, b, source, name);
	public Value CreateFSub(Value a, Value b, StringView name = default) => CreateBinOpFMF(.FSub, a, b, .(), name);
	public Value CreateFSubFMF(Value a, Value b, FMFSource source, StringView name = default) => CreateBinOpFMF(.FSub, a, b, source, name);
	public Value CreateFMul(Value a, Value b, StringView name = default) => CreateBinOpFMF(.FMul, a, b, .(), name);
	public Value CreateFMulFMF(Value a, Value b, FMFSource source, StringView name = default) => CreateBinOpFMF(.FMul, a, b, source, name);
	public Value CreateFDiv(Value a, Value b, StringView name = default) => CreateBinOpFMF(.FDiv, a, b, .(), name);
	public Value CreateFDivFMF(Value a, Value b, FMFSource source, StringView name = default) => CreateBinOpFMF(.FDiv, a, b, source, name);
	public Value CreateFRem(Value a, Value b, StringView name = default) => CreateBinOpFMF(.FRem, a, b, .(), name);
	public Value CreateFRemFMF(Value a, Value b, FMFSource source, StringView name = default) => CreateBinOpFMF(.FRem, a, b, source, name);
	public Value CreateUnOp(Opcode opcode, Value value, StringView name = default) => CreateFNegFMF(value, .(), name);
	public Value CreateFNeg(Value value, StringView name = default) => CreateFNegFMF(value, .(), name);
	public Value CreateFNegFMF(Value value, FMFSource source, StringView name = default)
	{
		if (CanFold(value))
		{
			let folded = ConstantFold.FoldUnary(.FNeg, (.)value);
			if (folded != null)
				return folded;
		}
		return Insert(new Instruction(.FNeg, value.mType, value) { mFlags = source.Get(mFastMath) }, name);
	}

	// Comparisons

	public Value CreateICmp(CmpPredicate predicate, Value a, Value b, StringView name = default) => Compare(predicate, a, b, name);
	/// The builder of LLVM takes a plain predicate, so samesign is not carried over.
	public Value CreateICmp(SameSignPredicate predicate, Value a, Value b, StringView name = default) => Compare(predicate.mPredicate, a, b, name);
	public Value CreateFCmp(CmpPredicate predicate, Value a, Value b, StringView name = default) => CreateFCmpFMF(predicate, a, b, .(), name);
	public Value CreateFCmpFMF(CmpPredicate predicate, Value a, Value b, FMFSource source, StringView name = default)
	{
		let result = Compare(predicate, a, b, name);
		if (result is CmpInst)
			((CmpInst)result).mFlags |= source.Get(mFastMath);
		return result;
	}
	public Value CreateCmp(CmpPredicate predicate, Value a, Value b, StringView name = default) =>
		predicate.IsInt ? CreateICmp(predicate, a, b, name) : CreateFCmp(predicate, a, b, name);
	public Value CreateCmp(SameSignPredicate predicate, Value a, Value b, StringView name = default) =>
		predicate.mPredicate.IsInt ? CreateICmp(predicate, a, b, name) : CreateFCmp(predicate.mPredicate, a, b, name);
	public Value CreateICmpEQ(Value a, Value b, StringView name = default) => CreateICmp(CmpPredicate.IEQ, a, b, name);
	public Value CreateICmpNE(Value a, Value b, StringView name = default) => CreateICmp(CmpPredicate.INE, a, b, name);
	public Value CreateICmpUGT(Value a, Value b, StringView name = default) => CreateICmp(CmpPredicate.IUGT, a, b, name);
	public Value CreateICmpUGE(Value a, Value b, StringView name = default) => CreateICmp(CmpPredicate.IUGE, a, b, name);
	public Value CreateICmpULT(Value a, Value b, StringView name = default) => CreateICmp(CmpPredicate.IULT, a, b, name);
	public Value CreateICmpULE(Value a, Value b, StringView name = default) => CreateICmp(CmpPredicate.IULE, a, b, name);
	public Value CreateICmpSGT(Value a, Value b, StringView name = default) => CreateICmp(CmpPredicate.ISGT, a, b, name);
	public Value CreateICmpSGE(Value a, Value b, StringView name = default) => CreateICmp(CmpPredicate.ISGE, a, b, name);
	public Value CreateICmpSLT(Value a, Value b, StringView name = default) => CreateICmp(CmpPredicate.ISLT, a, b, name);
	public Value CreateICmpSLE(Value a, Value b, StringView name = default) => CreateICmp(CmpPredicate.ISLE, a, b, name);
	public Value CreateFCmpOEQ(Value a, Value b, StringView name = default) => CreateFCmp(.OEQ, a, b, name);
	public Value CreateFCmpOGT(Value a, Value b, StringView name = default) => CreateFCmp(.OGT, a, b, name);
	public Value CreateFCmpOGE(Value a, Value b, StringView name = default) => CreateFCmp(.OGE, a, b, name);
	public Value CreateFCmpOLT(Value a, Value b, StringView name = default) => CreateFCmp(.OLT, a, b, name);
	public Value CreateFCmpOLE(Value a, Value b, StringView name = default) => CreateFCmp(.OLE, a, b, name);
	public Value CreateFCmpONE(Value a, Value b, StringView name = default) => CreateFCmp(.ONE, a, b, name);
	public Value CreateFCmpORD(Value a, Value b, StringView name = default) => CreateFCmp(.ORD, a, b, name);
	public Value CreateFCmpUNO(Value a, Value b, StringView name = default) => CreateFCmp(.UNO, a, b, name);
	public Value CreateFCmpUEQ(Value a, Value b, StringView name = default) => CreateFCmp(.UEQ, a, b, name);
	public Value CreateFCmpUNE(Value a, Value b, StringView name = default) => CreateFCmp(.UNE, a, b, name);
	public Value CreateIsNull(Value value, StringView name = default) => CreateICmpEQ(value, Constant.NullValue(value.mType), name);
	public Value CreateIsNotNull(Value value, StringView name = default) => CreateICmpNE(value, Constant.NullValue(value.mType), name);
	public Value CreateIsNeg(Value value, StringView name = default) => CreateICmpSLT(value, Constant.NullValue(value.mType), name);
	public Value CreateIsNotNeg(Value value, StringView name = default) => CreateICmpSGT(value, Constant.AllOnesValue(value.mType), name);

	// Conversions. None is needed for a value that has the type already.

	public Value CreateCast(Opcode opcode, Value value, IRType type, StringView name = default) => CreateCastFMF(opcode, value, type, .(), name);

	public Value CreateCastFMF(Opcode opcode, Value value, IRType type, FMFSource source, StringView name = default)
	{
		let result = Cast(opcode, value, type, name);
		let inst = result as Instruction;
		if ((result != value) && (inst != null))
			inst.mFlags |= FlagsFor(inst, source);
		return result;
	}

	public Value CreateTrunc(Value value, IRType type, StringView name = default, bool nuw = false, bool nsw = false) =>
		Cast(.Trunc, value, type, name, (nuw ? .NUW : .None) | (nsw ? .NSW : .None));
	public Value CreateZExt(Value value, IRType type, StringView name = default, bool isNonNeg = false) =>
		Cast(.ZExt, value, type, name, isNonNeg ? .NonNeg : .None);
	public Value CreateSExt(Value value, IRType type, StringView name = default) => CreateCast(.SExt, value, type, name);
	public Value CreateBitCast(Value value, IRType type, StringView name = default) => CreateCast(.BitCast, value, type, name);
	public Value CreatePtrToInt(Value value, IRType type, StringView name = default) => CreateCast(.PtrToInt, value, type, name);
	public Value CreatePtrToAddr(Value value, IRType type, StringView name = default) => CreateCast(.PtrToAddr, value, type, name);
	public Value CreateIntToPtr(Value value, IRType type, StringView name = default) => CreateCast(.IntToPtr, value, type, name);
	public Value CreateAddrSpaceCast(Value value, IRType type, StringView name = default) => CreateCast(.AddrSpaceCast, value, type, name);
	public Value CreateFPToUI(Value value, IRType type, StringView name = default) => CreateCast(.FPToUI, value, type, name);
	public Value CreateFPToSI(Value value, IRType type, StringView name = default) => CreateCast(.FPToSI, value, type, name);
	public Value CreateUIToFP(Value value, IRType type, StringView name = default) => CreateCast(.UIToFP, value, type, name);
	public Value CreateSIToFP(Value value, IRType type, StringView name = default) => CreateCast(.SIToFP, value, type, name);
	public Value CreateFPTrunc(Value value, IRType type, StringView name = default) => CreateCast(.FPTrunc, value, type, name);
	public Value CreateFPExt(Value value, IRType type, StringView name = default) => CreateCast(.FPExt, value, type, name);
	public Value CreateFPTruncFMF(Value value, IRType type, FMFSource source, StringView name = default) => CreateCastFMF(.FPTrunc, value, type, source, name);
	public Value CreateFPExtFMF(Value value, IRType type, FMFSource source, StringView name = default) => CreateCastFMF(.FPExt, value, type, source, name);
	public Value CreateZExtOrTrunc(Value value, IRType type, StringView name = default) => CreateIntCast(value, type, false, name);
	public Value CreateSExtOrTrunc(Value value, IRType type, StringView name = default) => CreateIntCast(value, type, true, name);
	public Value CreateIntCast(Value value, IRType type, bool isSigned, StringView name = default) =>
		CreateCast((value.mType.ScalarSizeInBits > type.ScalarSizeInBits) ? .Trunc : isSigned ? .SExt : .ZExt, value, type, name);
	public Value CreateZExtOrBitCast(Value value, IRType type, StringView name = default) =>
		CreateCast((value.mType.ScalarSizeInBits == type.ScalarSizeInBits) ? .BitCast : .ZExt, value, type, name);
	public Value CreateTruncOrBitCast(Value value, IRType type, StringView name = default) =>
		CreateCast((value.mType.ScalarSizeInBits == type.ScalarSizeInBits) ? .BitCast : .Trunc, value, type, name);
	public Value CreatePointerBitCastOrAddrSpaceCast(Value value, IRType type, StringView name = default) => PointerCast(value, type, name);
	public Value CreatePointerCast(Value value, IRType type, StringView name = default) => type.IsPtrOrPtrVector ? PointerCast(value, type, name) :
		CreatePtrToInt(value, type, name);
	public Value CreateBitOrPointerCast(Value value, IRType type, StringView name = default) =>
		CreateCast((value.mType.IsPtrOrPtrVector && type.IsIntOrIntVector) ? .PtrToInt : (value.mType.IsIntOrIntVector && type.IsPtrOrPtrVector) ? .IntToPtr :
			.BitCast, value, type, name);

	// Memory. An alignment of zero stands for the one the ABI asks for.

	uint64 AlignFor(IRType type, uint64 align) => (align != 0) ? align : mBlock.mFunc.DataLayout.ABIAlign(type);

	public MemoryInst CreateLoad(IRType type, Value pointer, StringView name = default) => Load(type, pointer, AlignFor(type, 0), name);
	public MemoryInst CreateAlignedLoad(IRType type, Value pointer, uint64 align, StringView name = default) => Load(type, pointer, AlignFor(type, align), name);
	public MemoryInst CreateAlignedLoad(IRType type, Value pointer, uint64 align, bool isVolatile, StringView name = default) =>
		Load(type, pointer, AlignFor(type, align), name, isVolatile);
	public MemoryInst CreateStore(Value value, Value pointer, bool isVolatile = false) => Store(value, pointer, AlignFor(value.mType, 0), isVolatile);
	public MemoryInst CreateAlignedStore(Value value, Value pointer, uint64 align, bool isVolatile = false) =>
		Store(value, pointer, AlignFor(value.mType, align), isVolatile);

	public Value CreateGEP(IRType sourceType, Value pointer, Span<Value> indices, StringView name = default, InstFlags flags = .None) =>
		GEP(sourceType, pointer, indices, name, flags);
	public Value CreateInBoundsGEP(IRType sourceType, Value pointer, Span<Value> indices, StringView name = default) =>
		GEP(sourceType, pointer, indices, name, .InBounds | .NUSW);
	public Value CreatePtrAdd(Value pointer, Value offset, StringView name = default, InstFlags flags = .None) => PtrAdd(pointer, offset, name, flags);
	public Value CreateInBoundsPtrAdd(Value pointer, Value offset, StringView name = default) => PtrAdd(pointer, offset, name, .InBounds | .NUSW);

	// Vectors and aggregates

	public Value CreateExtractElement(Value vector, Value index, StringView name = default) => ExtractElement(vector, index, name);
	public Value CreateExtractElement(Value vector, uint64 index, StringView name = default) => ExtractElement(vector, GetInt64(index), name);
	public Value CreateInsertElement(Value vector, Value element, Value index, StringView name = default) => InsertElement(vector, element, index, name);
	public Value CreateInsertElement(Value vector, Value element, uint64 index, StringView name = default) =>
		InsertElement(vector, element, GetInt64(index), name);
	public Value CreateShuffleVector(Value a, Value b, Span<int32> mask, StringView name = default) => Shuffle(a, b, mask, name);
	public Value CreateShuffleVector(Value a, Span<int32> mask, StringView name = default) => Shuffle(a, null, mask, name);
	public Value CreateExtractValue(Value aggregate, Span<uint32> indices, StringView name = default) => ExtractValue(aggregate, indices, name);
	public Value CreateExtractValue(Value aggregate, uint32 index, StringView name = default) => ExtractValue(aggregate, scope uint32[](index), name);
	public Value CreateInsertValue(Value aggregate, Value element, Span<uint32> indices, StringView name = default) => InsertValue(aggregate, element, indices, name);
	public Value CreateExtractValue(Value aggregate, int index, StringView name = default) => ExtractValue(aggregate, scope uint32[]((uint32)index), name);
	public Value CreateInsertValue(Value aggregate, Value element, int index, StringView name = default) =>
		InsertValue(aggregate, element, scope uint32[]((uint32)index), name);
	public Constant GetInt8(uint8 value) => mContext.GetInt(mContext.Int8Type, value);
	public Constant GetInt32(int value) => GetInt32((uint64)value);
	public Constant GetInt64(int value) => mContext.GetInt(mContext.Int64Type, (uint64)value);
	public Value CreateIsFPClass(Value value, FPClassTest classes, StringView name = default)
	{
		return CreateIntrinsic(IntrinsicID.IsFpclass, scope IRType[](value.mType), scope Value[](value, GetInt32((uint64)(uint32)(classes & .All))), .(), name);
	}
	public AllocaInst CreateAlloca(IRType type, int addressSpace, Value count, StringView name = default)
	{
		let layout = mBlock.mFunc.mModule.mDataLayout;
		return Insert(new AllocaInst(mContext.GetPointer(addressSpace), type, count ?? GetInt32((uint64)1), layout.PreferredAlign(type)), name);
	}

	public Value CreateInsertValue(Value aggregate, Value element, uint32 index, StringView name = default) =>
		InsertValue(aggregate, element, scope uint32[](index), name);

	public Value CreateVectorSplat(ElementCount count, Value value, StringView name = default)
	{
		let poison = mContext.GetPoison(IRType.Vector(value.mType, count));
		let inserted = InsertElement(poison, value, GetInt64(0), scope $"{name}.splatinsert");
		return Shuffle(inserted, null, scope int32[(int)count.mCount], scope $"{name}.splat");
	}
	public Value CreateVectorSplat(int count, Value value, StringView name = default) => CreateVectorSplat(ElementCount((.)count, false), value, name);

	public Value CreateVectorReverse(Value value, StringView name = default)
	{
		let type = value.mType;
		if (type.IsScalableVector)
			return CreateIntrinsic(.VectorReverse, scope IRType[](type), scope Value[](value), .(), name);
		let count = (int)type.NumElements;
		let mask = scope int32[count];
		for (int i < count)
			mask[i] = (.)(count - i - 1);
		return Shuffle(value, null, mask, name);
	}

	public Value CreateInsertVector(IRType type, Value source, Value sub, uint64 index, StringView name = default) =>
		CreateIntrinsic(.VectorInsert, scope IRType[](type, sub.mType), scope Value[](source, sub, GetInt64(index)), .(), name);
	public Value CreateExtractVector(IRType type, Value source, uint64 index, StringView name = default) =>
		CreateIntrinsic(.VectorExtract, scope IRType[](type, source.mType), scope Value[](source, GetInt64(index)), .(), name);

	public Value CreateVScale(IRType type, StringView name = default) => CreateIntrinsic(.Vscale, scope IRType[](type), default, .(), name);

	/// The size in bytes as a number of the type.
	public Value CreateTypeSize(IRType type, uint64 size, bool isScalable)
	{
		if (!isScalable || (size == 0))
			return mContext.GetInt(type, size);
		let scale = CreateVScale(type);
		return (size == 1) ? scale : CreateNUWMul(scale, mContext.GetInt(type, size));
	}
	public Value CreateElementCount(IRType type, ElementCount count) => CreateTypeSize(type, count.mCount, count.mScalable);

	// Calls

	public CallBase CreateCall(IRFunction func, Span<Value> args, StringView name = default) => CreateCall(func.mValueType, func, args, name);
	public CallBase CreateCall(IRType type, Value callee, Span<Value> args, StringView name = default)
	{
		let call = new CallBase(.Call, type, callee, args);
		if (mBundleSource != null)
			call.CopyOperandBundles(mBundleSource);
		call.mFlags |= FlagsFor(call, .());
		return Insert(call, name);
	}

	/// New calls get the operand bundles of this one.
	public CallBase mBundleSource;

	public CallBase CreateMemCpy(Value dst, uint64 dstAlign, Value src, uint64 srcAlign, Value size, bool isVolatile = false) =>
		CreateMemTransferInst(.Memcpy, dst, dstAlign, src, srcAlign, size, isVolatile);
	public CallBase CreateMemMove(Value dst, uint64 dstAlign, Value src, uint64 srcAlign, Value size, bool isVolatile = false) =>
		CreateMemTransferInst(.Memmove, dst, dstAlign, src, srcAlign, size, isVolatile);

	/// A private constant with the text.
	public GlobalVariable CreateGlobalString(StringView text, StringView name = "", bool addNull = true)
	{
		let bytes = scope String(text);
		if (addNull)
			bytes.Append('\0');
		let constant = mContext.GetString(bytes);
		let global = Module.AddGlobal(name, constant.mType, true, .Private, constant);
		global.mUnnamedAddr = .Global;
		global.mAlign = Module.mDataLayout.PreferredAlign(mContext.Int8Type);
		return global;
	}

	/// The distance between two pointers into the same object in units of the element type.
	public Value CreatePtrDiff(IRType elementType, Value a, Value b, StringView name = default)
	{
		let difference = CreateSub(CreatePtrToInt(a, mContext.Int64Type), CreatePtrToInt(b, mContext.Int64Type));
		return CreateSDiv(difference, GetInt64(Module.mDataLayout.AllocSize(elementType)), name, true);
	}

	/// Alignments of 0 are unknown.
	public CallBase CreateMemTransferInst(IntrinsicID id, Value dst, uint64 dstAlign, Value src, uint64 srcAlign, Value size, bool isVolatile = false)
	{
		let func = Intrinsic.Get(id).Declare(mBlock.mFunc.mModule, dst.mType, src.mType, size.mType);
		let call = CreateCall(func, scope Value[](dst, src, size, mContext.GetBool(isVolatile)));
		if (dstAlign != 0)
			call.AddParamAttr(0, .Alignment, dstAlign);
		if (srcAlign != 0)
			call.AddParamAttr(1, .Alignment, srcAlign);
		return call;
	}

	public CallBase CreateMemSet(Value ptr, Value value, Value size, uint64 align, bool isVolatile = false)
	{
		let func = Intrinsic.Get(.Memset).Declare(mBlock.mFunc.mModule, ptr.mType, size.mType);
		let call = CreateCall(func, scope Value[](ptr, value, size, mContext.GetBool(isVolatile)));
		if (align != 0)
			call.AddParamAttr(0, .Alignment, align);
		return call;
	}

	/// The source replaces flags of the builder.
	CallBase CallWithFlags(IRFunction func, Span<Value> args, StringView name, FMFSource source)
	{
		let call = CreateCall(func, args, name);
		if (InstCast.IsFPMathOperator(call) && source.mFlags.HasValue)
			call.mFlags = (call.mFlags & ~.FastMath) | source.mFlags.Value;
		return call;
	}

	public CallBase CreateIntrinsic(IntrinsicID id, Span<IRType> overloads, Span<Value> args, FMFSource source = .(), StringView name = default) =>
		CallWithFlags(Intrinsic.Get(id).Declare(Module, params overloads), args, name, source);

	/// Finds the overloaded types from the types of the result and the arguments.
	public CallBase CreateIntrinsic(IRType result, IntrinsicID id, Span<Value> args, FMFSource source = .(), StringView name = default)
	{
		let types = scope List<IRType>();
		for (let arg in args)
			types.Add(arg.mType);
		let intrinsic = Intrinsic.Get(id);
		let overloads = scope List<IRType>();
		if (!intrinsic.MatchSignature(mContext.GetFunction(result, types, false), overloads))
			Runtime.FatalError(scope $"wrong types for {intrinsic.mName}");
		return CallWithFlags(intrinsic.Declare(Module, params overloads), args, name, source);
	}

	public CallBase CreateUnaryIntrinsic(IntrinsicID id, Value value, FMFSource source = .(), StringView name = default) =>
		CreateIntrinsic(id, scope IRType[](value.mType), scope Value[](value), source, name);

	public Value CreateBinaryIntrinsic(IntrinsicID id, Value a, Value b, FMFSource source = .(), StringView name = default)
	{
		let func = Intrinsic.Get(id).Declare(Module, a.mType);
		if (CanFold(a) && (b is Constant))
		{
			let folded = FoldIntrinsic(id, (.)a, (.)b, func.mValueType.ReturnType);
			if (folded != null)
				return folded;
		}
		return CallWithFlags(func, scope Value[](a, b), name, source);
	}

	public Value CreateCopySign(Value a, Value b, FMFSource source = .(), StringView name = default) => CreateBinaryIntrinsic(.Copysign, a, b, source, name);
	public Value CreateMinNum(Value a, Value b, FMFSource source = .(), StringView name = default) => CreateBinaryIntrinsic(.Minnum, a, b, source, name);
	public Value CreateMaxNum(Value a, Value b, FMFSource source = .(), StringView name = default) => CreateBinaryIntrinsic(.Maxnum, a, b, source, name);
	public Value CreateLdexp(Value value, Value exponent, FMFSource source = .(), StringView name = default) =>
		CreateIntrinsic(.Ldexp, scope IRType[](value.mType, exponent.mType), scope Value[](value, exponent), source, name);
	public CallBase CreateAndReduce(Value vector) => CreateUnaryIntrinsic(.VectorReduceAnd, vector);
	public CallBase CreateOrReduce(Value vector) => CreateUnaryIntrinsic(.VectorReduceOr, vector);
	public CallBase CreateAddReduce(Value vector) => CreateUnaryIntrinsic(.VectorReduceAdd, vector);
	public CallBase CreateXorReduce(Value vector) => CreateUnaryIntrinsic(.VectorReduceXor, vector);
	public CallBase CreateAssumption(Value condition) => CreateIntrinsic(.Assume, default, scope Value[](condition));

	public CallBase CreateMaskedLoad(IRType type, Value pointer, uint64 align, Value mask, Value passThru = null, StringView name = default)
	{
		let call = CreateIntrinsic(.MaskedLoad, scope IRType[](type, pointer.mType), scope Value[](pointer, mask, passThru ?? mContext.GetPoison(type)), .(), name);
		call.SetParamAlign(0, align);
		return call;
	}

	public CallBase CreateMaskedStore(Value value, Value pointer, uint64 align, Value mask)
	{
		let call = CreateIntrinsic(.MaskedStore, scope IRType[](value.mType, pointer.mType), scope Value[](value, pointer, mask));
		call.SetParamAlign(1, align);
		return call;
	}

	// Other instructions

	public Value CreateSelect(Value condition, Value ifTrue, Value ifFalse, StringView name = default, Instruction metadataFrom = null) =>
		CreateSelectFMF(condition, ifTrue, ifFalse, .(), name, metadataFrom);

	public Value CreateSelectFMF(Value condition, Value ifTrue, Value ifFalse, FMFSource source, StringView name = default, Instruction metadataFrom = null)
	{
		let result = Select(condition, ifTrue, ifFalse, name, metadataFrom);
		let select = result as Instruction;
		// Folding can give one of the operands.
		if ((select != null) && (result != ifTrue) && (result != ifFalse))
			select.mFlags |= FlagsFor(select, source);
		return result;
	}

	public Value CreateSelectWithUnknownProfile(Value condition, Value ifTrue, Value ifFalse, StringView passName, StringView name = default) =>
		SelectWithUnknownProfile(condition, ifTrue, ifFalse, passName, name);

	public Value CreateSelectFMFWithUnknownProfile(Value condition, Value ifTrue, Value ifFalse, FMFSource source, StringView passName, StringView name = default)
	{
		let result = SelectWithUnknownProfile(condition, ifTrue, ifFalse, passName, name);
		let select = result as Instruction;
		if ((select != null) && (result != ifTrue) && (result != ifFalse))
			select.mFlags |= FlagsFor(select, source);
		return result;
	}

	public Value CreateFreeze(Value value, StringView name = default) => Insert(new Instruction(.Freeze, value.mType, value), name);

	public PHINode CreatePHI(IRType type, int numReserved = 0, StringView name = default)
	{
		let phi = new PHINode(type);
		phi.mFlags |= FlagsFor(phi, .());
		return Insert(phi, name);
	}

	public Instruction CreateBr(BasicBlock target) => Br(target);
	public Instruction CreateUnreachable() => Unreachable();
	public Instruction CreateCondBr(Value condition, BasicBlock ifTrue, BasicBlock ifFalse, Instruction metadataFrom)
	{
		let result = CondBr(condition, ifTrue, ifFalse);
		if (metadataFrom != null)
		{
			for (let kind in MDKind[?](.Prof, .Unpredictable))
				result.SetMetadata((.)kind, metadataFrom.GetMetadata((.)kind));
		}
		return result;
	}
	public Instruction CreateCondBr(Value condition, BasicBlock ifTrue, BasicBlock ifFalse, MDNode weights = null, MDNode unpredictable = null)
	{
		let result = CondBr(condition, ifTrue, ifFalse);
		if (weights != null)
			result.SetMetadata((.)MDKind.Prof, weights);
		if (unpredictable != null)
			result.SetMetadata((.)MDKind.Unpredictable, unpredictable);
		return result;
	}
	public Instruction CreateSwitch(Value value, BasicBlock otherwise) => Insert(new Instruction(.Switch, mContext.VoidType, value, otherwise));
}
