// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/Analysis.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

static class CodeGenAnalysis
{
	/// The number of the scalar at the indices, if all scalars in the type are counted in order.
	public static int ComputeLinearIndex(IRType type, Span<uint32> indices, int current = 0)
	{
		if (indices.IsEmpty)
			return current;
		if (type.IsStruct)
		{
			var index = current;
			for (int i < (int)indices[0])
				index += CountLeaves(type.mContained[i]);
			return ComputeLinearIndex(type.mContained[indices[0]], indices.Slice(1), index);
		}
		if (type.IsArray)
			return ComputeLinearIndex(type.ElementType, indices.Slice(1), current + CountLeaves(type.ElementType) * (int)indices[0]);
		return current + 1;
	}

	/// The scalars in a type. An empty struct has none.
	public static int CountLeaves(IRType type)
	{
		if (type.IsStruct)
		{
			int count = 0;
			for (let element in type.mContained)
				count += CountLeaves(element);
			return count;
		}
		return type.IsArray ? CountLeaves(type.ElementType) * (int)type.NumElements : 1;
	}

	/// Lists the scalars in a type, with their offsets in bytes in memory.
	public static void ComputeValueTypes(DataLayout layout, IRType type, List<IRType> types, List<uint64> offsets = null, uint64 start = 0)
	{
		if (type.IsStruct)
		{
			let structLayout = (offsets != null) ? layout.GetStructLayout(type) : null;
			for (let element in type.mContained)
				ComputeValueTypes(layout, element, types, offsets, start + ((structLayout != null) ? structLayout.mOffsets[@element.Index] : 0));
		}
		else if (type.IsArray)
		{
			let size = layout.AllocSize(type.ElementType);
			for (uint64 i < type.NumElements)
				ComputeValueTypes(layout, type.ElementType, types, offsets, start + i * size);
		}
		else if (!type.IsVoid)
		{
			types.Add(type);
			offsets?.Add(start);
		}
	}

	/// The same as value types. Those in memory differ from them for some pointers.
	public static void ComputeValueVTs(TargetLoweringBase lowering, DataLayout layout, IRType type, List<EVT> valueVTs, List<EVT> memoryVTs = null, List<uint64> offsets = null,
		uint64 start = 0)
	{
		let types = scope List<IRType>();
		ComputeValueTypes(layout, type, types, offsets, start);
		for (let part in types)
		{
			valueVTs.Add(lowering.GetValueType(layout, part));
			memoryVTs?.Add(lowering.GetMemValueType(layout, part));
		}
	}

	/// The type information that a clause of a landing pad names, or null for one that catches everything.
	public static GlobalValue ExtractTypeInfo(Value value)
	{
		let stripped = value.StripPointerCasts();
		if (let global = stripped as GlobalVariable)
		{
			if (global.Name == "llvm.eh.catch.all.value")
				return global.Initializer as GlobalValue;
		}
		return stripped as GlobalValue;
	}

	public static CondCode GetFCmpCondCode(CmpPredicate predicate)
	{
		switch (predicate)
		{
		case .FFalse: return .SETFALSE;
		case .OEQ: return .SETOEQ;
		case .OGT: return .SETOGT;
		case .OGE: return .SETOGE;
		case .OLT: return .SETOLT;
		case .OLE: return .SETOLE;
		case .ONE: return .SETONE;
		case .ORD: return .SETO;
		case .UNO: return .SETUO;
		case .UEQ: return .SETUEQ;
		case .UGT: return .SETUGT;
		case .UGE: return .SETUGE;
		case .ULT: return .SETULT;
		case .ULE: return .SETULE;
		case .UNE: return .SETUNE;
		case .FTrue: return .SETTRUE;
		default: Runtime.FatalError("not a comparison of floating-point numbers");
		}
	}

	public static CondCode GetFCmpCodeWithoutNaN(CondCode condition)
	{
		switch (condition)
		{
		case .SETOEQ, .SETUEQ: return .SETEQ;
		case .SETONE, .SETUNE: return .SETNE;
		case .SETOLT, .SETULT: return .SETLT;
		case .SETOLE, .SETULE: return .SETLE;
		case .SETOGT, .SETUGT: return .SETGT;
		case .SETOGE, .SETUGE: return .SETGE;
		default: return condition;
		}
	}

	public static CondCode GetICmpCondCode(CmpPredicate predicate)
	{
		switch (predicate)
		{
		case .IEQ: return .SETEQ;
		case .INE: return .SETNE;
		case .ISLE: return .SETLE;
		case .IULE: return .SETULE;
		case .ISGE: return .SETGE;
		case .IUGE: return .SETUGE;
		case .ISLT: return .SETLT;
		case .IULT: return .SETULT;
		case .ISGT: return .SETGT;
		case .IUGT: return .SETUGT;
		default: Runtime.FatalError("not a comparison of integers");
		}
	}

	// Tail calls

	static bool IsNoopBitcast(IRType a, IRType b, TargetLoweringBase lowering) => (a == b) || (a.IsPointer && b.IsPointer) ||
		(a.IsVector && b.IsVector && lowering.IsTypeLegal(EVT.Of(a)) && lowering.IsTypeLegal(EVT.Of(b)));

	/// Looks through instructions that change nothing in the register. path is where the value is in an aggregate, the innermost index first.
	/// bits gets the smallest width it was truncated to.
	static Value GetNoopInput(Value start, List<uint32> path, ref int bits, TargetLoweringBase lowering, DataLayout layout)
	{
		var value = start;
		while (true)
		{
			let inst = value as Instruction;
			if ((inst == null) || (inst.NumOperands == 0))
				return value;
			Value input = null;
			let operand = inst.GetOperand(0);
			switch (inst.mOpcode)
			{
			case .BitCast:
				if (IsNoopBitcast(operand.mType, inst.mType, lowering))
					input = operand;
			case .GetElementPtr:
				if (((GetElementPtrInst)inst).HasAllZeroIndices)
					input = operand;
			case .IntToPtr:
				if (!inst.mType.IsVector && (layout.PointerBits() == operand.mType.BitWidth))
					input = operand;
			case .PtrToInt:
				if (!inst.mType.IsVector && (layout.PointerBits() == inst.mType.BitWidth))
					input = operand;
			case .Trunc:
				if (lowering.AllowTruncateForTailCall(operand.mType, inst.mType))
				{
					bits = Math.Min(bits, inst.mType.PrimitiveSizeInBits);
					input = operand;
				}
			case .InsertValue:
				let insert = (ValueIndexInst)inst;
				let count = insert.mIndices.Count;
				bool isSame = path.Count >= count;
				for (int i = 0; isSame && (i < count); i++)
					isSame = insert.mIndices[i] == path[path.Count - 1 - i];
				if (isSame)
				{
					// The value we look for was inserted here.
					path.RemoveRange(path.Count - count, count);
					input = inst.GetOperand(1);
				}
				else
					input = operand;
			case .ExtractValue:
				let extract = (ValueIndexInst)inst;
				for (int i = extract.mIndices.Count - 1; i >= 0; i--)
					path.Add(extract.mIndices[i]);
				input = operand;
			default:
				if (let call = inst as CallBase)
				{
					let returned = call.ReturnedArgument;
					if ((returned != null) && IsNoopBitcast(returned.mType, inst.mType, lowering))
						input = returned;
				}
			}
			if (input == null)
				return value;
			value = input;
		}
	}

	/// Whether a scalar that is returned is one of the call's, with nothing in between that produces bits.
	static bool SlotOnlyDiscardsData(Value returned, Value called, List<uint32> returnPath, List<uint32> callPath, bool allowDifferingSizes, TargetLoweringBase lowering,
		DataLayout layout)
	{
		// The return may drop bits that the caller of this function does not see.
		int bitsRequired = int32.MaxValue;
		let returnedInput = GetNoopInput(returned, returnPath, ref bitsRequired, lowering, layout);
		if (returnedInput is UndefValue)
			return true;
		int bitsProvided = int32.MaxValue;
		let calledInput = GetNoopInput(called, callPath, ref bitsProvided, lowering, layout);
		if ((calledInput != returnedInput) || (callPath.Count != returnPath.Count))
			return false;
		for (int i < callPath.Count)
		{
			if (callPath[i] != returnPath[i])
				return false;
		}
		return (bitsProvided >= bitsRequired) && (allowDifferingSizes || (bitsProvided == bitsRequired));
	}

	/// Walks over the scalars in a type.
	class LeafWalker
	{
		List<IRType> mTypes = new .() ~ delete _;
		public List<uint32> mPath = new .() ~ delete _;

		static bool HasIndex(IRType type, uint32 index) => index < (type.IsArray ? type.NumElements : (uint64)type.mContained.Count);
		IRType Leaf => mTypes.Back.GetTypeAtIndex(mPath.Back);
		public IRType LeafType => Leaf;

		/// Goes to the next leaf, which may be an aggregate without elements.
		bool Advance()
		{
			while (!mPath.IsEmpty && !HasIndex(mTypes.Back, mPath.Back + 1))
			{
				mPath.PopBack();
				mTypes.PopBack();
			}
			if (mPath.IsEmpty)
				return false;
			mPath.Back++;
			var deeper = Leaf;
			while (deeper.IsAggregate)
			{
				if (!HasIndex(deeper, 0))
					return true;
				mTypes.Add(deeper);
				mPath.Add(0);
				deeper = deeper.GetTypeAtIndex(0);
			}
			return true;
		}

		/// Goes to the first scalar and returns false if there is none.
		public bool First(IRType type)
		{
			var next = type;
			while (next.IsAggregate && HasIndex(next, 0))
			{
				mTypes.Add(next);
				mPath.Add(0);
				next = next.GetTypeAtIndex(0);
			}
			if (mPath.IsEmpty)
				return true;
			return Leaf.IsAggregate ? Next() : true;
		}

		public bool Next()
		{
			repeat
			{
				if (!Advance())
					return false;
			}
			while (Leaf.IsAggregate);
			return true;
		}
	}

	/// Whether nothing happens between the call and the return that a tail call would leave out.
	public static bool IsInTailCallPosition(CallBase call, TargetLoweringBase lowering, bool returnsFirstArg = false)
	{
		let block = call.mParent;
		let terminator = block.Terminator;
		let isReturn = terminator.mOpcode == .Ret;
		// A block that ends in unreachable has no register to restore, but only guaranteed tail calls make use of that.
		if (!isReturn && ((!lowering.mTM.mOptions.mGuaranteedTailCallOpt && (call.mCallingConv != CallingConv.cTail) && (call.mCallingConv != CallingConv.cSwiftTail)) ||
			(terminator.mOpcode != .Unreachable)))
			return false;
		for (var inst = terminator.mPrev; inst != call; inst = inst.mPrev)
		{
			if (inst == null)
				return false;
			if (inst.IsDebugOrPseudoInst)
				continue;
			switch (inst.IntrinsicID)
			{
			case .LifetimeEnd, .Assume, .ExperimentalNoaliasScopeDecl, .FakeUse:
				continue;
			default:
			}
			if (inst.MayHaveSideEffects || inst.MayReadMemory || !ValueTracking.IsSafeToSpeculativelyExecute(inst))
				return false;
		}
		return ReturnTypeIsEligibleForTailCall(block.mFunc, call, isReturn ? terminator : null, lowering, returnsFirstArg);
	}

	public static bool AttributesPermitTailCall(IRFunction func, CallBase call, out bool allowDifferingSizes)
	{
		allowDifferingSizes = true;
		let caller = func.mAttributes.mRet, callee = call.mAttributes.mRet;
		bool Has(AttributeSet set, AttrKind kind) => (set != null) && (set.Get(kind) != null);
		// The caller of this function relies on the extension, so the one we call has to do it.
		bool ignoreZExt = false, ignoreSExt = false;
		if (Has(caller, .ZExt))
		{
			if (!Has(callee, .ZExt))
				return false;
			allowDifferingSizes = false;
			ignoreZExt = true;
		}
		else if (Has(caller, .SExt))
		{
			if (!Has(callee, .SExt))
				return false;
			allowDifferingSizes = false;
			ignoreSExt = true;
		}
		let isUnused = !call.HasUses;

		void Collect(AttributeSet set, bool isCallee, List<IRAttribute> attributes)
		{
			if (set == null)
				return;
			for (let attribute in set.mAttrs)
			{
				switch (attribute.mKind)
				{
				// These say something about the value but do not change how it is returned.
				case .Alignment, .Dereferenceable, .DereferenceableOrNull, .NoAlias, .NonNull, .NoUndef, .Range, .NoFPClass:
				case .ZExt:
					if (!ignoreZExt && !(isCallee && isUnused))
						attributes.Add(attribute);
				case .SExt:
					if (!ignoreSExt && !(isCallee && isUnused))
						attributes.Add(attribute);
				default:
					attributes.Add(attribute);
				}
			}
		}
		let callerAttributes = scope List<IRAttribute>(), calleeAttributes = scope List<IRAttribute>();
		Collect(caller, false, callerAttributes);
		Collect(callee, true, calleeAttributes);
		if (callerAttributes.Count != calleeAttributes.Count)
			return false;
		for (int i < callerAttributes.Count)
		{
			if (IRAttribute.Compare(callerAttributes[i], calleeAttributes[i]) != 0)
				return false;
		}
		return true;
	}

	/// Whether the function returns what the call returns, with ret being null if it does not return.
	public static bool ReturnTypeIsEligibleForTailCall(IRFunction func, CallBase call, Instruction ret, TargetLoweringBase lowering, bool returnsFirstArg = false)
	{
		if ((ret == null) || (ret.NumOperands == 0))
			return true;
		let returned = ret.GetOperand(0);
		if (returned is UndefValue)
			return true;
		if (!AttributesPermitTailCall(func, call, let allowDifferingSizes))
			return false;
		// A function such as memcpy returns its first argument, which is what is returned here.
		if (returnsFirstArg)
			return true;

		let returnWalker = scope LeafWalker(), callWalker = scope LeafWalker();
		if (!returnWalker.First(returned.mType))
			return true;
		var callIsEmpty = !callWalker.First(call.mType);
		// A scalar that is returned beyond those of the call has to be undefined.
		Value called = call;
		repeat
		{
			if (callIsEmpty)
				called = func.Context.GetUndef(returnWalker.LeafType);
			let returnPath = scope List<uint32>(), callPath = scope List<uint32>();
			for (int i = returnWalker.mPath.Count - 1; i >= 0; i--)
				returnPath.Add(returnWalker.mPath[i]);
			for (int i = callWalker.mPath.Count - 1; i >= 0; i--)
				callPath.Add(callWalker.mPath[i]);
			if (!SlotOnlyDiscardsData(returned, called, returnPath, callPath, allowDifferingSizes, lowering, func.mModule.mDataLayout))
				return false;
			callIsEmpty = !callWalker.Next();
		}
		while (returnWalker.Next());
		return true;
	}

	public static bool FuncReturnsFirstArgOfCall(CallBase call)
	{
		let terminator = call.mParent.Terminator;
		return (terminator.mOpcode == .Ret) && (terminator.NumOperands != 0) && (call.mNumArgs != 0) && (terminator.GetOperand(0) == call.GetOperand(0));
	}
}
