// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/{SelectionDAGBuilder,TargetLowering}.cpp and llvm/include/llvm/CodeGen/TargetLowering.h (calls and copies of memory)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

/// A copy or fill of memory with a known size.
struct MemOp
{
	public uint64 mSize;
	public bool mDestAlignCanChange;
	public uint64 mDestAlign;
	/// Two stores may write the same bytes.
	public bool mAllowOverlap;
	public bool mIsMemset;
	public bool mIsZeroMemset;
	/// The source is a constant that can become immediate operands.
	public bool mIsMemcpyStrSrc;
	public uint64 mSourceAlign;

	public static Self Copy(uint64 size, bool destAlignCanChange, uint64 destAlign, uint64 sourceAlign, bool isVolatile, bool isStrSrc = false)
	{
		Self op = default;
		op.mSize = size;
		op.mDestAlignCanChange = destAlignCanChange;
		op.mDestAlign = destAlign;
		op.mAllowOverlap = !isVolatile;
		op.mIsMemcpyStrSrc = isStrSrc;
		op.mSourceAlign = sourceAlign;
		return op;
	}

	public static Self Set(uint64 size, bool destAlignCanChange, uint64 destAlign, bool isZero, bool isVolatile)
	{
		Self op = default;
		op.mSize = size;
		op.mDestAlignCanChange = destAlignCanChange;
		op.mDestAlign = destAlign;
		op.mAllowOverlap = !isVolatile;
		op.mIsMemset = true;
		op.mIsZeroMemset = isZero;
		return op;
	}

	public bool IsFixedDestAlign => !mDestAlignCanChange;
	public bool IsMemcpy => !mIsMemset;
	public bool IsMemcpyWithFixedDestAlign => IsMemcpy && !mDestAlignCanChange;
	public bool IsSourceAligned(uint64 alignment) => mIsMemset || (mSourceAlign % alignment == 0);
	public bool IsDestAligned(uint64 alignment) => mDestAlignCanChange || (mDestAlign % alignment == 0);
	public bool IsAligned(uint64 alignment) => IsSourceAligned(alignment) && IsDestAligned(alignment);
}

/// An argument of a call that is about to be lowered.
struct ArgListEntry
{
	/// Null if the argument does not come from IR.
	public Value mValue;
	public SDValue mNode;
	/// The type before softening of floating-point numbers.
	public IRType mOrigType;
	public IRType mType;
	public bool mIsSExt, mIsZExt, mIsNoExt, mIsInReg, mIsSRet, mIsNest, mIsByVal, mIsByRef, mIsInAlloca, mIsPreallocated, mIsReturned, mIsSwiftSelf, mIsSwiftAsync;
	public bool mIsSwiftError, mIsCFGuardTarget;
	/// 0 if none is given.
	public uint64 mAlign;
	/// Of what the pointer points to.
	public IRType mIndirectType;

	public this(SDValue node, IRType type, Value value = null)
	{
		this = default;
		mValue = value;
		mNode = node;
		mOrigType = type;
		mType = type;
	}

	public void SetAttributes(CallBase call, int index) mut
	{
		mIsSExt = call.ParamHasAttr(index, .SExt);
		mIsZExt = call.ParamHasAttr(index, .ZExt);
		mIsNoExt = call.ParamHasAttr(index, .NoExt);
		mIsInReg = call.ParamHasAttr(index, .InReg);
		mIsSRet = call.ParamHasAttr(index, .StructRet);
		mIsNest = call.ParamHasAttr(index, .Nest);
		mIsByVal = call.ParamHasAttr(index, .ByVal);
		mIsPreallocated = call.ParamHasAttr(index, .Preallocated);
		mIsInAlloca = call.ParamHasAttr(index, .InAlloca);
		mIsReturned = call.ParamHasAttr(index, .Returned);
		mIsSwiftSelf = call.ParamHasAttr(index, .SwiftSelf);
		mIsSwiftAsync = call.ParamHasAttr(index, .SwiftAsync);
		mIsSwiftError = call.ParamHasAttr(index, .SwiftError);
		mAlign = call.GetParamStackAlign(index);
		if (mIsByVal && (mAlign == 0))
			mAlign = call.GetGivenParamAlign(index);
		mIndirectType = mIsSRet ? call.GetParamType(index, .StructRet) : (mIsInAlloca ? call.GetParamType(index, .InAlloca) :
			(mIsPreallocated ? call.GetParamType(index, .Preallocated) : (mIsByVal ? call.GetParamType(index, .ByVal) : null)));
	}
}

/// Everything a target has to know to lower a call.
class CallLoweringInfo
{
	public readonly SelectionDAG mDAG;
	public SDLoc mLoc;
	public SDValue mChain;
	/// The type before softening of floating-point numbers.
	public IRType mOrigRetType;
	public IRType mRetType;
	public bool mRetSExt, mRetZExt, mIsVarArg, mIsInReg, mDoesNotReturn, mIsConvergent, mIsPatchPoint, mIsPreallocated, mNoMerge;
	public bool mIsReturnValueUsed = true;
	/// The target clears this if a tail call is not possible.
	public bool mIsTailCall;
	public bool mIsPostTypeLegalization;
	public int mNumFixedArgs = -1;
	public uint32 mCallConv = CallingConv.cC;
	public SDValue mCallee;
	public List<ArgListEntry> mArgs = new .() ~ delete _;
	/// Null for a call that is not in IR.
	public CallBase mCall;
	/// The parts of arguments, and what comes back.
	public List<OutputArg> mOuts = new .() ~ delete _;
	public List<SDValue> mOutValues = new .() ~ delete _;
	public List<InputArg> mIns = new .() ~ delete _;
	public List<SDValue> mInValues = new .() ~ delete _;
	public ConstantInt mCFIType;
	public SDValue mConvergenceControlToken;
	public GlobalValue mDeactivationSymbol;

	public this(SelectionDAG dag)
	{
		mDAG = dag;
	}

	/// For a function of a library. The arguments have to be there already.
	public void SetLibCallee(uint32 convention, IRType resultType, SDValue callee, IRType origResultType = null)
	{
		mOrigRetType = origResultType ?? resultType;
		mRetType = resultType;
		mCallee = callee;
		mCallConv = convention;
		mNumFixedArgs = mArgs.Count;
		mDAG.mTLI.MarkLibCallAttributes(mDAG.mMF, convention, mArgs);
	}

	public void SetLibCallee(RTLIB libcall, IRType resultType, IRType origResultType = null)
	{
		let lowering = mDAG.mTLI;
		let name = lowering.GetLibcallName(libcall);
		if (name.IsEmpty)
			CodeGenError.Fatal(libcall.IsKnown ? scope $"no function for the library call {libcall}" : "unsupported library call operation");
		SetLibCallee(lowering.GetLibcallCallingConv(libcall), resultType, mDAG.GetExternalSymbol(name, lowering.GetPointerTy(mDAG.mDataLayout)), origResultType);
	}

	/// For an intrinsic or a similar call whose attributes for the result are given.
	public void SetCallee(uint32 convention, IRType resultType, SDValue callee, AttributeSet resultAttributes = null)
	{
		mRetType = mOrigRetType = resultType;
		bool Has(AttrKind kind) => (resultAttributes != null) && (resultAttributes.Get(kind) != null);
		mIsInReg = Has(.InReg);
		mRetSExt = Has(.SExt);
		mRetZExt = Has(.ZExt);
		mNoMerge = Has(.NoMerge);
		mCallee = callee;
		mCallConv = convention;
		mNumFixedArgs = mArgs.Count;
	}

	public void SetCallee(IRType resultType, IRType functionType, SDValue callee, CallBase call)
	{
		mRetType = mOrigRetType = resultType;
		mIsInReg = call.GetRetAttr(.InReg) != null;
		mDoesNotReturn = call.HasFnAttr(.NoReturn) || ((call.mOpcode != .Invoke) && (call.mNext != null) && (call.mNext.mOpcode == .Unreachable));
		mIsVarArg = functionType.mVarArg;
		mIsReturnValueUsed = call.HasUses;
		mRetSExt = call.GetRetAttr(.SExt) != null;
		mRetZExt = call.GetRetAttr(.ZExt) != null;
		mNoMerge = call.HasFnAttr(.NoMerge);
		mCallee = callee;
		mCallConv = call.mCallingConv;
		mNumFixedArgs = functionType.NumParams;
		mCall = call;
	}
}

struct MakeLibCallOptions
{
	/// The types before softening, if mIsSoften is set.
	public Span<EVT> mOpsBeforeSoften;
	public EVT mResultBeforeSoften;
	/// Types to use for operands, null for that of the node.
	public Span<IRType> mOpsTypeOverrides;
	public bool mIsSigned, mDoesNotReturn, mDiscardResult, mIsPostTypeLegalization, mIsSoften;

	/// The types have to live until the call is made.
	public void SetTypesBeforeSoften(Span<EVT> operands, EVT result) mut
	{
		mOpsBeforeSoften = operands;
		mResultBeforeSoften = result;
		mIsSoften = true;
	}
}

extension TargetLoweringBase
{
	/// Whether a call can still be a tail call if the result is truncated.
	public virtual bool AllowTruncateForTailCall(IRType from, IRType to) => false;
	public virtual uint64 GetABIAlignmentForCallingConv(IRType type, DataLayout layout) => layout.ABIAlign(type);
}

extension TargetLowering
{
	// Costs that decide how memory is copied

	public virtual bool IsTruncateFree(IRType from, IRType to) => false;
	public virtual bool IsTruncateFree(EVT from, EVT to) => false;
	/// The same for a certain value, whose node may make a difference.
	public virtual bool IsTruncateFree(SDValue value, EVT to) => IsTruncateFree(value.Type, to);
	public virtual bool IsZExtFree(IRType from, IRType to) => false;
	/// The same as for types, unless the target knows that value is already extended.
	public virtual bool IsZExtFree(SDValue value, EVT to) => IsZExtFree(value.Type, to);
	public virtual bool IsLegalStoreImmediate(int64 value) => true;
	public virtual bool ShouldConvertConstantLoadToIntImm(APInt value, IRType type) => false;
	public virtual bool IsExtractSubvectorCheap(EVT result, EVT source, int index) => false;
	/// Whether an element of a vector with bits bits can be stored without cost. index gets which one to take.
	public virtual bool ShallExtractConstSplatVectorElementToStore(IRType vector, int bits, out int index)
	{
		index = 0;
		return false;
	}
	/// Whether pointer arithmetic keeps its own node.
	public virtual bool ShouldPreservePtrArith(IRFunction func, EVT pointer) => false;

	/// The type with which to start a copy, or MVT.Other to leave that to the caller.
	public virtual EVT GetOptimalMemOpType(MemOp op, AttributeList attributes) => MVT.Other;
	/// Whether loads and stores of a type keep all bits.
	public virtual bool IsSafeMemOpType(MVT type) => true;

	/// Lists the types with which to copy or fill memory. It fails if that would take more than limit of them.
	public virtual bool FindOptimalMemOpLowering(List<EVT> types, int limit, MemOp op, int destAddressSpace, int sourceAddressSpace, AttributeList attributes)
	{
		if ((limit != int.MaxValue) && op.IsMemcpyWithFixedDestAlign && (op.mSourceAlign < op.mDestAlign))
			return false;
		var type = GetOptimalMemOpType(op, attributes);
		if (type == MVT.Other)
		{
			// Use the largest integer type whose alignment is fine.
			var candidate = MVT.cLastInteger;
			if (op.IsFixedDestAlign)
			{
				while ((op.mDestAlign < (uint64)candidate.Bits / 8) && !AllowsMisalignedMemoryAccesses(candidate, destAddressSpace, op.mDestAlign, .None, ?))
					candidate = Previous(candidate);
			}
			var legal = MVT.cLastInteger;
			while (!IsTypeLegal(legal))
				legal = Previous(legal);
			type = EVT(candidate).BitsGT(legal) ? legal : candidate;
		}

		int count = 0;
		var size = op.mSize;
		while (size != 0)
		{
			var bytes = (uint64)type.Bits / 8;
			while (bytes > size)
			{
				// The rest takes smaller types.
				var smaller = type;
				bool isFound = false;
				if (type.IsVector || type.IsFloatingPoint)
				{
					smaller = (type.Bits > 64) ? MVT.i64 : MVT.i32;
					if (IsOperationLegalOrCustom(ISD.STORE, smaller) && IsSafeMemOpType(smaller.Simple))
						isFound = true;
					else if ((smaller == MVT.i64) && IsOperationLegalOrCustom(ISD.STORE, MVT.f64) && IsSafeMemOpType(.f64))
					{
						smaller = MVT.f64;
						isFound = true;
					}
				}
				if (!isFound)
				{
					repeat
					{
						smaller = Previous(smaller.Simple);
						if (smaller == MVT.i8)
							break;
					}
					while (!IsSafeMemOpType(smaller.Simple));
				}
				let smallerBytes = (uint64)smaller.Bits / 8;

				// Instead, the last access may begin in the one before it.
				int fast = 0;
				if ((count != 0) && op.mAllowOverlap && (smallerBytes < size) &&
					AllowsMisalignedMemoryAccesses(type, destAddressSpace, op.IsFixedDestAlign ? op.mDestAlign : 1, .None, out fast) && (fast != 0))
					bytes = size;
				else
				{
					type = smaller;
					bytes = smallerBytes;
				}
			}
			if (++count > limit)
				return false;
			types.Add(type);
			size -= bytes;
		}
		return true;
	}

	static MVT Previous(MVT type) => (.)((int)type - 1);

	// Addresses

	/// Removes a node that the target puts around symbols.
	public virtual SDValue UnwrapAddress(SDValue address) => address;

	/// Whether node is a global plus a constant.
	public bool IsGAPlusOffset(SDNode node, out GlobalValue global, out int64 offset)
	{
		global = null;
		offset = 0;
		return AddGAPlusOffset(node, ref global, ref offset);
	}

	bool AddGAPlusOffset(SDNode wrapped, ref GlobalValue global, ref int64 offset)
	{
		let node = UnwrapAddress(.(wrapped, 0)).mNode;
		if (let address = node as GlobalAddressSDNode)
		{
			global = address.mGlobal;
			offset += address.mOffset;
			return true;
		}
		if (!node.IsAnyAdd)
			return false;
		SDNode other;
		if (AddGAPlusOffset(node[0].mNode, ref global, ref offset))
			other = node[1].mNode;
		else if (AddGAPlusOffset(node[1].mNode, ref global, ref offset))
			other = node[0].mNode;
		else
			return false;
		let constant = other as ConstantSDNode;
		if (constant == null)
			return false;
		offset += constant.SExtValue;
		return true;
	}

	// Values in registers

	/// These let a target do the work of GetCopyFromParts and GetCopyToParts.
	public virtual SDValue JoinRegisterPartsIntoValue(SelectionDAG dag, SDLoc loc, Span<SDValue> parts, MVT partVT, EVT valueVT, uint32? convention) => default;
	public virtual bool SplitValueIntoRegisterParts(SelectionDAG dag, SDLoc loc, SDValue value, Span<SDValue> parts, MVT partVT, uint32? convention) => false;
	/// The type to which a returned integer is extended.
	public virtual EVT GetTypeForExtReturn(EVT type, int32 extendKind)
	{
		let min = GetRegisterType(MVT.i32);
		return type.BitsLT(min) ? min : type;
	}
	public virtual bool FunctionArgumentNeedsConsecutiveRegisters(IRType type, uint32 convention, bool isVarArg, DataLayout layout) => false;
	public virtual bool SupportSwiftError => false;

	// Calls

	public virtual void MarkLibCallAttributes(MachineFunction func, uint32 convention, List<ArgListEntry> args)
	{
	}
	public virtual bool ShouldSignExtendTypeInLibCall(IRType type, bool isSigned) => isSigned;
	public virtual bool ShouldExtendTypeInLibCall(EVT type) => true;
	/// Whether the result fits into the registers for it. If not, the caller passes a pointer to a place for it.
	public virtual bool CanLowerReturn(uint32 convention, MachineFunction func, bool isVarArg, List<OutputArg> outs, IRType returnType) => true;
	/// These turn arguments, calls and returns into nodes. They return the chain and add the values that come in.
	public virtual SDValue LowerFormalArguments(SDValue chain, uint32 convention, bool isVarArg, List<InputArg> ins, SDLoc loc, SelectionDAG dag, List<SDValue> inValues) =>
		Runtime.FatalError("the target does not lower arguments");
	public virtual SDValue LowerCall(CallLoweringInfo info, List<SDValue> inValues) => Runtime.FatalError("the target does not lower calls");
	public virtual SDValue LowerReturn(SDValue chain, uint32 convention, bool isVarArg, List<OutputArg> outs, List<SDValue> outValues, SDLoc loc, SelectionDAG dag) =>
		Runtime.FatalError("the target does not lower returns");
	/// Whether the result of node is only returned. chain gets that of the return.
	public virtual bool IsUsedByReturnOnly(SDNode node, ref SDValue chain) => false;

	/// How a function returns a value.
	public void GetReturnInfo(IRType returnType, uint32 convention, bool isSExt, bool isZExt, bool isInReg, DataLayout layout, List<OutputArg> outs)
	{
		let types = scope List<IRType>();
		CodeGenAnalysis.ComputeValueTypes(layout, returnType, types);
		ArgFlags flags = default;
		flags.mIsInReg = isInReg;
		flags.mIsSExt = isSExt;
		flags.mIsZExt = isZExt && !isSExt;
		for (let type in types)
		{
			var valueVT = GetValueType(layout, type);
			if ((isSExt || isZExt) && valueVT.IsInteger)
				valueVT = GetTypeForExtReturn(valueVT, isSExt ? ISD.SIGN_EXTEND : ISD.ZERO_EXTEND);
			let partVT = GetRegisterTypeForCallingConv(convention, valueVT);
			for (int i < GetNumRegistersForCallingConv(convention, valueVT))
				outs.Add(.(flags, partVT, valueVT, type, 0, 0));
		}
	}

	public void GetReturnInfo(IRFunction func, List<OutputArg> outs) =>
		GetReturnInfo(func.ReturnType, func.mCallingConv, func.mAttributes.HasRet(.SExt), func.mAttributes.HasRet(.ZExt), func.mAttributes.HasRet(.InReg), func.mModule.mDataLayout, outs);

	/// Whether a call that node is lowered to can be a tail call.
	public bool IsInTailCallPosition(SelectionDAG dag, SDNode node, ref SDValue chain)
	{
		let func = dag.Source;
		if (func.GetFnAttribute("disable-tail-calls")?.mString == "true")
			return false;
		if (func.mAttributes.mRet != null)
		{
			for (let attribute in func.mAttributes.mRet.mAttrs)
			{
				switch (attribute.mKind)
				{
				case .Alignment, .Dereferenceable, .DereferenceableOrNull, .NoAlias, .NonNull, .NoUndef, .Range, .NoFPClass:
				default: return false;
				}
			}
		}
		return IsUsedByReturnOnly(node, ref chain);
	}

	/// Calls a function of the runtime library with operands. The chain is that of the entry if none is given.
	public (SDValue result, SDValue chain) MakeLibCall(SelectionDAG dag, RTLIB libcall, EVT resultVT, Span<SDValue> operands, MakeLibCallOptions options, SDLoc loc,
		SDValue chain = default)
	{
		let context = dag.mContext;
		let call = scope CallLoweringInfo(dag);
		call.mLoc = loc;
		call.mChain = chain.IsValid ? chain : dag.EntryNode;
		for (int i < operands.Length)
		{
			let given = (i < options.mOpsTypeOverrides.Length) ? options.mOpsTypeOverrides[i] : null;
			var entry = ArgListEntry(operands[i], given ?? operands[i].Type.GetType(context));
			if (options.mIsSoften)
				entry.mOrigType = options.mOpsBeforeSoften[i].GetType(context);
			entry.mIsSExt = ShouldSignExtendTypeInLibCall(entry.mType, options.mIsSigned);
			entry.mIsZExt = !entry.mIsSExt;
			if (options.mIsSoften && !ShouldExtendTypeInLibCall(options.mOpsBeforeSoften[i]))
				entry.mIsSExt = entry.mIsZExt = false;
			call.mArgs.Add(entry);
		}
		let returnType = resultVT.GetType(context);
		var origReturnType = returnType;
		call.mRetSExt = ShouldSignExtendTypeInLibCall(returnType, options.mIsSigned);
		call.mRetZExt = !call.mRetSExt;
		if (options.mIsSoften)
		{
			origReturnType = options.mResultBeforeSoften.GetType(context);
			if (!ShouldExtendTypeInLibCall(options.mResultBeforeSoften))
				call.mRetSExt = call.mRetZExt = false;
		}
		call.SetLibCallee(libcall, returnType, origReturnType);
		call.mDoesNotReturn = options.mDoesNotReturn;
		call.mIsReturnValueUsed = !options.mDiscardResult;
		call.mIsPostTypeLegalization = options.mIsPostTypeLegalization;
		return LowerCallTo(call);
	}

	public (SDValue result, SDValue chain) MakeLibCall(SelectionDAG dag, RTLIB libcall, EVT resultVT, SDValue operand, MakeLibCallOptions options, SDLoc loc,
		SDValue chain = default)
	{
		SDValue[?] operands = .(operand);
		return MakeLibCall(dag, libcall, resultVT, operands, options, loc, chain);
	}

	/// Splits arguments into registers, has the target make the call, and puts the result together. Both values are missing after a tail call.
	public (SDValue result, SDValue chain) LowerCallTo(CallLoweringInfo info)
	{
		let dag = info.mDAG;
		let layout = dag.mDataLayout;
		info.mIns.Clear();
		var returnTypes = scope List<IRType>();
		var offsets = scope List<uint64>();
		CodeGenAnalysis.ComputeValueTypes(layout, info.mOrigRetType, returnTypes, offsets);
		var returnVTs = scope List<EVT>();
		if (info.mRetType != info.mOrigRetType)
		{
			Runtime.Assert(returnTypes.Count == 1, "only single values are softened");
			returnVTs.Add(GetValueType(layout, info.mRetType));
		}
		else
		{
			for (let type in returnTypes)
				returnVTs.Add(GetValueType(layout, type));
		}

		if (info.mIsPostTypeLegalization)
		{
			// The result has to consist of legal types.
			let oldTypes = scope List<IRType>(returnTypes.GetEnumerator()), oldVTs = scope List<EVT>(returnVTs.GetEnumerator());
			let oldOffsets = scope List<uint64>(offsets.GetEnumerator());
			returnTypes.Clear();
			returnVTs.Clear();
			offsets.Clear();
			for (int i < oldVTs.Count)
			{
				let registerVT = GetRegisterType(oldVTs[i]);
				for (int j < GetNumRegisters(oldVTs[i]))
				{
					returnTypes.Add(oldTypes[i]);
					returnVTs.Add(registerVT);
					offsets.Add(oldOffsets[i] + (uint64)(j * registerVT.Bits / 8));
				}
			}
		}

		let returnOuts = scope List<OutputArg>();
		GetReturnInfo(info.mRetType, info.mCallConv, info.mRetSExt, info.mRetZExt, info.mIsInReg, layout, returnOuts);
		let canLowerReturn = CanLowerReturn(info.mCallConv, dag.mMF, info.mIsVarArg, returnOuts, info.mRetType);
		SDValue demoteSlot = default;
		int demoteIndex = 0;
		if (!canLowerReturn)
		{
			// Pass the address of a place in the frame.
			let alignment = layout.PreferredAlign(info.mRetType);
			demoteIndex = dag.mMF.mFrame.CreateObject((.)layout.AllocSize(info.mRetType), alignment);
			demoteSlot = dag.GetFrameIndex(demoteIndex, GetFrameIndexTy(layout));
			var entry = ArgListEntry(demoteSlot, dag.mContext.GetPointer(layout.mAllocaAddressSpace));
			entry.mIsSRet = true;
			entry.mAlign = alignment;
			entry.mIndirectType = info.mRetType;
			info.mArgs.Insert(0, entry);
			info.mNumFixedArgs++;
			info.mRetType = info.mOrigRetType = dag.mContext.VoidType;
			// The place would be gone.
			info.mIsTailCall = false;
		}
		else
		{
			let needsBlock = FunctionArgumentNeedsConsecutiveRegisters(info.mRetType, info.mCallConv, info.mIsVarArg, layout);
			for (int i < returnVTs.Count)
			{
				ArgFlags flags = default;
				flags.mIsInConsecutiveRegs = needsBlock;
				flags.mIsInConsecutiveRegsLast = needsBlock && (i == returnVTs.Count - 1);
				if (info.mRetType.IsPointer)
				{
					flags.mIsPointer = true;
					flags.mPointerAddressSpace = (.)info.mRetType.AddressSpace;
				}
				flags.mIsSExt = info.mRetSExt;
				flags.mIsZExt = info.mRetZExt;
				flags.mIsInReg = info.mIsInReg;
				let registerVT = GetRegisterTypeForCallingConv(info.mCallConv, returnVTs[i]);
				for (int j < GetNumRegistersForCallingConv(info.mCallConv, returnVTs[i]))
					info.mIns.Add(.(flags, registerVT, returnVTs[i], returnTypes[i], info.mIsReturnValueUsed, InputArg.cNoArgIndex, 0));
			}
		}

		if (SupportSwiftError)
		{
			// Such an argument also comes back.
			for (let arg in info.mArgs)
			{
				if (!arg.mIsSwiftError)
					continue;
				ArgFlags flags = default;
				flags.mIsSwiftError = true;
				info.mIns.Add(.(flags, GetPointerTy(layout), GetPointerTy(layout), dag.mContext.GetPointer(0), true, InputArg.cNoArgIndex, 0));
			}
		}

		info.mOuts.Clear();
		info.mOutValues.Clear();
		let types = scope List<IRType>();
		let parts = scope List<SDValue>();
		for (int i < info.mArgs.Count)
		{
			let arg = info.mArgs[i];
			types.Clear();
			CodeGenAnalysis.ComputeValueTypes(layout, arg.mOrigType, types);
			let finalType = arg.mIsByVal ? arg.mIndirectType : arg.mType;
			let needsBlock = FunctionArgumentNeedsConsecutiveRegisters(finalType, info.mCallConv, info.mIsVarArg, layout);
			for (int value < types.Count)
			{
				let origType = types[value];
				let type = (arg.mType != arg.mOrigType) ? arg.mType : origType;
				let valueVT = GetValueType(layout, type);
				let node = SDValue(arg.mNode.mNode, arg.mNode.mResNo + value);
				let flags = GetArgFlags(info, arg, type, finalType, i, value, needsBlock, layout);

				let partVT = GetRegisterTypeForCallingConv(info.mCallConv, valueVT);
				let numParts = GetNumRegistersForCallingConv(info.mCallConv, valueVT);
				let extendKind = arg.mIsSExt ? ISD.SIGN_EXTEND : (arg.mIsZExt ? ISD.ZERO_EXTEND : ISD.ANY_EXTEND);
				var partFlags = flags;
				// The callee returns this argument. That helps only if the registers hold the same bits.
				if (arg.mIsReturned && !node.Type.IsVector && canLowerReturn)
				{
					Runtime.Assert((info.mRetType == arg.mType) || (info.mRetType.IsPointer && arg.mType.IsPointer && (info.mRetType.AddressSpace == arg.mType.AddressSpace)),
						"a returned argument has another type than the result");
					if ((numParts * partVT.Bits == valueVT.Bits) || ((extendKind != ISD.ANY_EXTEND) && (info.mRetSExt == arg.mIsSExt) && (info.mRetZExt == arg.mIsZExt)))
						partFlags.mIsReturned = true;
				}
				parts.Clear();
				parts.Resize(numParts);
				dag.GetCopyToParts(info.mLoc, node, parts, partVT, info.mCall, info.mCallConv, extendKind);
				for (int j < numParts)
				{
					var part = OutputArg(partFlags, parts[j].Type.Simple, valueVT, origType, i, j * parts[j].Type.StoreSize);
					if ((numParts > 1) && (j == 0))
						part.mFlags.mIsSplit = true;
					else if (j != 0)
					{
						part.mFlags.mOrigAlign = 1;
						if (j == numParts - 1)
							part.mFlags.mIsSplitEnd = true;
					}
					info.mOuts.Add(part);
					info.mOutValues.Add(parts[j]);
				}
				if (needsBlock && (value == types.Count - 1))
					info.mOuts[info.mOuts.Count - 1].mFlags.mIsInConsecutiveRegsLast = true;
			}
		}

		info.mInValues.Clear();
		info.mChain = LowerCall(info, info.mInValues);
		Runtime.Assert(info.mChain.IsValid && (info.mChain.Type == MVT.Other), "the target did not return a chain");
		if (info.mIsTailCall)
		{
			dag.SetRoot(info.mChain);
			return default;
		}

		let values = scope List<SDValue>();
		if (!canLowerReturn)
		{
			// The function wrote the result to the frame.
			let chains = scope List<SDValue>();
			let pointerVT = GetPointerTy(layout, layout.mAllocaAddressSpace);
			let alignment = dag.mMF.GetObjectAlign(demoteIndex);
			for (int i < returnVTs.Count)
			{
				let address = dag.GetMemBasePlusOffset(demoteSlot, dag.GetConstant(offsets[i], info.mLoc, pointerVT), info.mLoc, .NoUnsignedWrap);
				let load = dag.GetLoad(returnVTs[i], info.mLoc, info.mChain, address, .FixedStack(dag.mMF, demoteIndex, (.)offsets[i]), alignment);
				values.Add(load);
				chains.Add(load.GetValue(1));
			}
			info.mChain = dag.GetNode(ISD.TokenFactor, info.mLoc, MVT.Other, (Span<SDValue>)chains);
		}
		else
		{
			let assertOpcode = info.mRetSExt ? ISD.AssertSext : (info.mRetZExt ? ISD.AssertZext : 0);
			int register = 0;
			for (let type in returnVTs)
			{
				let count = GetNumRegistersForCallingConv(info.mCallConv, type);
				values.Add(dag.GetCopyFromParts(info.mLoc, .(info.mInValues.Ptr + register, count), GetRegisterTypeForCallingConv(info.mCallConv, type), type, null, info.mChain,
					info.mCallConv, assertOpcode));
				register += count;
			}
			// A function without a result, or one whose result is an empty struct.
			if (values.IsEmpty)
				return (default, info.mChain);
		}
		let result = dag.GetNode(ISD.MERGE_VALUES, info.mLoc, dag.GetVTList(returnVTs), (Span<SDValue>)values);
		return (result, info.mChain);
	}

	ArgFlags GetArgFlags(CallLoweringInfo info, ArgListEntry arg, IRType type, IRType finalType, int index, int value, bool needsBlock, DataLayout layout)
	{
		ArgFlags flags = default;
		// The alignment of the type, however the value is split.
		let origAlign = GetABIAlignmentForCallingConv(type, layout);
		flags.mOrigAlign = origAlign;
		flags.mIsVarArg = index >= info.mNumFixedArgs;
		if (type.IsPointer)
		{
			flags.mIsPointer = true;
			flags.mPointerAddressSpace = (.)type.AddressSpace;
		}
		flags.mIsZExt = arg.mIsZExt;
		flags.mIsSExt = arg.mIsSExt;
		flags.mIsNoExt = arg.mIsNoExt;
		if (arg.mIsInReg)
		{
			flags.mIsInReg = true;
			if ((info.mCallConv == CallingConv.cX86VectorCall) && finalType.IsStruct)
			{
				flags.mIsHva = true;
				flags.mIsHvaStart = value == 0;
			}
		}
		flags.mIsSRet = arg.mIsSRet;
		flags.mIsSwiftSelf = arg.mIsSwiftSelf;
		flags.mIsSwiftAsync = arg.mIsSwiftAsync;
		flags.mIsSwiftError = arg.mIsSwiftError;
		flags.mIsCFGuardTarget = arg.mIsCFGuardTarget;
		flags.mIsByRef = arg.mIsByRef;
		flags.mIsPreallocated = arg.mIsPreallocated;
		flags.mIsInAlloca = arg.mIsInAlloca;
		// The conventions treat the other two like byval.
		flags.mIsByVal = arg.mIsByVal || arg.mIsPreallocated || arg.mIsInAlloca;
		if (flags.mIsByVal)
		{
			flags.mByValSize = (.)layout.AllocSize(arg.mIndirectType);
			flags.mMemAlign = (arg.mAlign != 0) ? arg.mAlign : GetByValTypeAlignment(arg.mIndirectType, layout);
		}
		else
			flags.mMemAlign = (arg.mAlign != 0) ? arg.mAlign : origAlign;
		flags.mIsNest = arg.mIsNest;
		flags.mIsInConsecutiveRegs = needsBlock;
		return flags;
	}
}
