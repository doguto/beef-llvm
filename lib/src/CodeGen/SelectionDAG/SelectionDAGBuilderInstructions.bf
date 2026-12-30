// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAGBuilder.cpp (instructions without memory)
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.CodeGen;

extension SelectionDAGBuilder
{
	EVT TypeOf(Value value) => TLI.GetValueType(Layout, value.mType);

	/// The fast-math flags of an operation, if it can have some.
	static SDNodeFlags FlagsOf(User user) => user.IsFPMathOperation ? .FromFMF(user.OperatorFlags) : .None;

	/// One of the values of an aggregate, which are results of one node.
	static SDValue Part(SDValue value, int index) => .(value.mNode, value.mResNo + (.)index);

	/// Sets the value of an aggregate.
	void SetValues(Value inst, List<EVT> types, List<SDValue> values) =>
		SetValue(inst, mDAG.GetNode(ISD.MERGE_VALUES, Loc, mDAG.GetVTList((Span<EVT>)types), values));

	void VisitUnary(User inst, int32 opcode)
	{
		let value = GetValue(inst.GetOperand(0));
		SetValue(inst, mDAG.GetNode(opcode, Loc, value.Type, value, FlagsOf(inst)));
	}

	static SDNodeFlags WrapFlagsOf(User inst) => SDNodeFlags.None.With(.NoSignedWrap, inst.HasNoSignedWrap).With(.NoUnsignedWrap, inst.HasNoUnsignedWrap)
		.With(.Exact, inst.IsExact);

	void VisitBinary(User inst, int32 opcode)
	{
		let flags = WrapFlagsOf(inst).With(.Disjoint, inst.IsDisjoint) | FlagsOf(inst);
		let lhs = GetValue(inst.GetOperand(0));
		let rhs = GetValue(inst.GetOperand(1));
		SetValue(inst, mDAG.GetNode(opcode, Loc, lhs.Type, lhs, rhs, flags));
	}

	void VisitShift(User inst, int32 opcode)
	{
		let value = GetValue(inst.GetOperand(0));
		var amount = GetValue(inst.GetOperand(1));
		let amountVT = TLI.GetShiftAmountTy(value.Type, Layout);
		// Amounts that do not fit are poison, so that truncating is fine.
		if (!inst.mType.IsVector && (amount.Type != amountVT))
			amount = mDAG.GetZExtOrTrunc(amount, Loc, amountVT);
		SetValue(inst, mDAG.GetNode(opcode, Loc, value.Type, value, amount, WrapFlagsOf(inst)));
	}

	void VisitICmp(User inst, CmpPredicate predicate)
	{
		var lhs = GetValue(inst.GetOperand(0));
		var rhs = GetValue(inst.GetOperand(1));
		let condition = CodeGenAnalysis.GetICmpCondCode(predicate);
		let memoryVT = TLI.GetMemValueType(Layout, inst.GetOperand(0).mType);
		// Pointers may have a different size in memory. Compare that.
		if (lhs.Type != memoryVT)
		{
			lhs = mDAG.GetPtrExtOrTrunc(lhs, Loc, memoryVT);
			rhs = mDAG.GetPtrExtOrTrunc(rhs, Loc, memoryVT);
		}
		let inserter = scope SDFlagInserter(mDAG, SDNodeFlags.None.With(.SameSign, inst.HasSameSign));
		SetValue(inst, mDAG.GetSetCC(Loc, TypeOf(inst), lhs, rhs, condition));
	}

	void VisitFCmp(User inst, CmpPredicate predicate)
	{
		let lhs = GetValue(inst.GetOperand(0));
		let rhs = GetValue(inst.GetOperand(1));
		var condition = CodeGenAnalysis.GetFCmpCondCode(predicate);
		let flags = FlagsOf(inst);
		if (flags.Has(.NoNaNs) || TLI.mTM.mOptions.mNoNaNsFPMath)
			condition = CodeGenAnalysis.GetFCmpCodeWithoutNaN(condition);
		let inserter = scope SDFlagInserter(mDAG, flags);
		SetValue(inst, mDAG.GetSetCC(Loc, TypeOf(inst), lhs, rhs, condition));
	}

	/// Whether a comparison goes away if the selects become minimums and maximums.
	static bool HasOnlySelectUsers(Value condition)
	{
		for (let user in condition.Users)
		{
			if ((user as Instruction)?.mOpcode != .Select)
				return false;
		}
		return true;
	}

	void VisitSelect(Instruction inst)
	{
		let types = scope List<EVT>();
		CodeGenAnalysis.ComputeValueVTs(TLI, Layout, inst.mType, types);
		if (types.IsEmpty)
			return;
		let condition = GetValue(inst.GetOperand(0));
		var ifTrue = GetValue(inst.GetOperand(1));
		var ifFalse = GetValue(inst.GetOperand(2));
		int32 opcode = condition.Type.IsVector ? ISD.VSELECT : ISD.SELECT;
		bool isAbs = false, isNegated = false, isMinMax = false;
		let flags = FlagsOf(inst).With(.Unpredictable, inst.GetMetadata((.)MDKind.Unpredictable) != null);

		bool hasSameTypes = true;
		for (let type in types)
			hasSameTypes &= type == types[0];
		if (hasSameTypes)
		{
			// Look at the type that the operation will have.
			var type = types[0];
			while (TLI.GetTypeAction(type) != .Legal)
				type = TLI.GetTypeToTransformTo(type);
			// Without a select of vectors, operations with scalars are better if there are some.
			let usesScalars = type.IsVector && !TLI.IsOperationLegalOrCustom(ISD.VSELECT, type);
			bool IsAvailable(int32 opcode) => TLI.IsOperationLegalOrCustom(opcode, type) || (usesScalars && TLI.IsOperationLegalOrCustom(opcode, type.Scalar));

			Value lhs = null, rhs = null;
			let pattern = ValueTracking.MatchSelectPattern(inst, ref lhs, ref rhs);
			int32 better = ISD.DELETED_NODE;
			switch (pattern.mFlavor)
			{
			case .UMax: better = ISD.UMAX;
			case .UMin: better = ISD.UMIN;
			case .SMax: better = ISD.SMAX;
			case .SMin: better = ISD.SMIN;
			case .FMinNum, .FMaxNum:
				let number = (pattern.mFlavor == .FMinNum) ? ISD.FMINNUM : ISD.FMAXNUM;
				// Not for those that return a NaN.
				if ((pattern.mNaNBehavior == .ReturnsOther) || ((pattern.mNaNBehavior == .ReturnsAny) && IsAvailable(number)))
					better = number;
			case .NAbs, .Abs:
				isAbs = true;
				isNegated = pattern.mFlavor == .NAbs;
				better = ISD.ABS;
			default:
			}
			if (isAbs)
			{
				opcode = better;
				ifTrue = GetValue(lhs);
			}
			// The comparison has to go away with the select.
			else if ((better != ISD.DELETED_NODE) && IsAvailable(better) && HasOnlySelectUsers(inst.GetOperand(0)))
			{
				opcode = better;
				ifTrue = GetValue(lhs);
				ifFalse = GetValue(rhs);
				isMinMax = true;
			}
		}

		let values = scope List<SDValue>(types.Count);
		for (int i < types.Count)
		{
			let first = Part(ifTrue, i);
			let type = first.Type;
			if (isAbs)
			{
				let abs = mDAG.GetNode(opcode, Loc, type, first);
				values.Add(isNegated ? mDAG.GetNegative(abs, Loc, type) : abs);
			}
			else if (isMinMax)
				values.Add(mDAG.GetNode(opcode, Loc, type, first, Part(ifFalse, i), flags));
			else
				values.Add(mDAG.GetNode(opcode, Loc, type, condition, first, Part(ifFalse, i), flags));
		}
		SetValues(inst, types, values);
	}

	// Casts

	void VisitSimpleCast(User inst, int32 opcode, SDNodeFlags flags = .None)
	{
		let value = GetValue(inst.GetOperand(0));
		SetValue(inst, mDAG.GetNode(opcode, Loc, TypeOf(inst), value, flags));
	}

	void VisitTrunc(User inst) => VisitSimpleCast(inst, ISD.TRUNCATE, WrapFlagsOf(inst));

	void VisitZExt(User inst)
	{
		let value = GetValue(inst.GetOperand(0));
		let type = TypeOf(inst);
		// With a clear sign bit, both are the same.
		if (inst.HasNonNeg && TLI.IsSExtCheaperThanZExt(value.Type, type))
			SetValue(inst, mDAG.GetNode(ISD.SIGN_EXTEND, Loc, type, value));
		else
			SetValue(inst, mDAG.GetNode(ISD.ZERO_EXTEND, Loc, type, value, SDNodeFlags.None.With(.NonNeg, inst.HasNonNeg)));
	}

	void VisitFPTrunc(User inst)
	{
		let value = GetValue(inst.GetOperand(0));
		let loc = Loc;
		SetValue(inst, mDAG.GetNode(ISD.FP_ROUND, loc, TypeOf(inst), value, mDAG.GetTargetConstant(0, loc, TLI.GetPointerTy(Layout)), FlagsOf(inst)));
	}

	void VisitPtrToInt(User inst)
	{
		var value = GetValue(inst.GetOperand(0));
		value = mDAG.GetPtrExtOrTrunc(value, Loc, TLI.GetMemValueType(Layout, inst.GetOperand(0).mType));
		SetValue(inst, mDAG.GetZExtOrTrunc(value, Loc, TypeOf(inst)));
	}

	void VisitIntToPtr(User inst)
	{
		var value = GetValue(inst.GetOperand(0));
		value = mDAG.GetZExtOrTrunc(value, Loc, TLI.GetMemValueType(Layout, inst.mType));
		SetValue(inst, mDAG.GetPtrExtOrTrunc(value, Loc, TypeOf(inst)));
	}

	void VisitBitCast(User inst)
	{
		let value = GetValue(inst.GetOperand(0));
		let type = TypeOf(inst);
		if (type != value.Type)
			SetValue(inst, mDAG.GetNode(ISD.BITCAST, Loc, type, value));
		// Constant hoisting marks a constant that should not be folded with a cast to its own type.
		else if (let constant = inst.GetOperand(0) as ConstantInt)
			SetValue(inst, mDAG.GetConstant(constant.mValue, Loc, type, false, true));
		else
			SetValue(inst, value);
	}

	void VisitAddrSpaceCast(User inst)
	{
		let source = inst.GetOperand(0);
		var value = GetValue(source);
		let from = source.mType.ScalarType.AddressSpace, to = inst.mType.ScalarType.AddressSpace;
		if (!TLI.mTM.IsNoopAddrSpaceCast(from, to))
			value = mDAG.GetAddrSpaceCast(Loc, TypeOf(inst), value, from, to);
		SetValue(inst, value);
	}

	// Vectors

	void VisitInsertElement(User inst)
	{
		let vector = GetValue(inst.GetOperand(0));
		let element = GetValue(inst.GetOperand(1));
		let index = mDAG.GetZExtOrTrunc(GetValue(inst.GetOperand(2)), Loc, TLI.GetVectorIdxTy(Layout));
		SetValue(inst, mDAG.GetNode(ISD.INSERT_VECTOR_ELT, Loc, TypeOf(inst), vector, element, index));
	}

	void VisitExtractElement(User inst)
	{
		let vector = GetValue(inst.GetOperand(0));
		let index = mDAG.GetZExtOrTrunc(GetValue(inst.GetOperand(1)), Loc, TLI.GetVectorIdxTy(Layout));
		SetValue(inst, mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, Loc, TypeOf(inst), vector, index));
	}

	void VisitShuffleVector(User inst)
	{
		var first = GetValue(inst.GetOperand(0));
		var second = GetValue(inst.GetOperand(1));
		let mask = scope List<int32>();
		bool isSplatOfFirst = true;
		for (let index in (inst is ShuffleVectorInst) ? ((ShuffleVectorInst)inst).mMask : ((ConstantExpr)inst).mMask)
		{
			mask.Add((.)index);
			isSplatOfFirst &= index == 0;
		}
		let loc = Loc;
		let type = TypeOf(inst);
		let sourceVT = first.Type;
		if (type.IsScalableVector)
		{
			if (!isSplatOfFirst)
				CodeGenError.Fatal("shuffle of scalable vectors");
			let element = mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, sourceVT.Scalar, first, mDAG.GetVectorIdxConstant(0, loc));
			SetValue(inst, mDAG.GetNode(ISD.SPLAT_VECTOR, loc, type, element));
			return;
		}

		// The node needs operands of the type of the result.
		let sourceCount = sourceVT.Count;
		let count = mask.Count;
		if (sourceCount == count)
		{
			SetValue(inst, mDAG.GetVectorShuffle(type, loc, first, second, mask));
			return;
		}

		if (sourceCount < count)
		{
			if (count % sourceCount == 0)
			{
				// Each part can be one of the sources.
				let sources = scope int[count / sourceCount];
				sources.SetAll(-1);
				bool isConcat = true;
				for (int i < count)
				{
					let index = mask[i];
					if (index < 0)
						continue;
					let known = sources[i / sourceCount];
					if ((index % sourceCount != i % sourceCount) || ((known >= 0) && (known != index / sourceCount)))
					{
						isConcat = false;
						break;
					}
					sources[i / sourceCount] = index / sourceCount;
				}
				if (isConcat)
				{
					let parts = scope List<SDValue>();
					for (let part in sources)
						parts.Add((part < 0) ? mDAG.GetUndef(sourceVT) : ((part == 0) ? first : second));
					SetValue(inst, mDAG.GetNode(ISD.CONCAT_VECTORS, loc, type, parts));
					return;
				}
			}

			// Widen the sources with undefined elements.
			let paddedCount = (count + sourceCount - 1) / sourceCount * sourceCount;
			let paddedVT = EVT.Vector(type.Scalar, paddedCount);
			let undef = mDAG.GetUndef(sourceVT);
			let parts = scope List<SDValue>();
			parts.Add(first);
			for (int i = 1; i < paddedCount / sourceCount; i++)
				parts.Add(undef);
			let wideFirst = mDAG.GetNode(ISD.CONCAT_VECTORS, loc, paddedVT, parts);
			parts[0] = second;
			let wideSecond = mDAG.GetNode(ISD.CONCAT_VECTORS, loc, paddedVT, parts);
			for (var index in ref mask)
			{
				if (index >= sourceCount)
					index += (.)(paddedCount - sourceCount);
			}
			while (mask.Count < paddedCount)
				mask.Add(-1);
			var result = mDAG.GetVectorShuffle(paddedVT, loc, wideFirst, wideSecond, mask);
			if (count != paddedCount)
				result = mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, result, mDAG.GetVectorIdxConstant(0, loc));
			SetValue(inst, result);
			return;
		}

		// The sources are longer. Try to extract an aligned part of each.
		int[2] starts = .(-1, -1);
		bool canExtract = true;
		for (let index in mask)
		{
			if (index < 0)
				continue;
			let input = (index >= sourceCount) ? 1 : 0;
			let start = (index - input * sourceCount) / count * count;
			if ((start + count > sourceCount) || ((starts[input] >= 0) && (starts[input] != start)))
				canExtract = false;
			starts[input] = start;
		}
		if ((starts[0] < 0) && (starts[1] < 0))
		{
			SetValue(inst, mDAG.GetUndef(type));
			return;
		}
		if (canExtract)
		{
			SDValue Extract(SDValue value, int start) => (start < 0) ? mDAG.GetUndef(type) :
				mDAG.GetNode(ISD.EXTRACT_SUBVECTOR, loc, type, value, mDAG.GetVectorIdxConstant((uint64)start, loc));
			first = Extract(first, starts[0]);
			second = Extract(second, starts[1]);
			for (var index in ref mask)
			{
				if (index >= sourceCount)
					index -= (.)(sourceCount + starts[1] - count);
				else if (index >= 0)
					index -= (.)starts[0];
			}
			SetValue(inst, mDAG.GetVectorShuffle(type, loc, first, second, mask));
			return;
		}
		let elements = scope List<SDValue>();
		for (let index in mask)
		{
			if (index < 0)
			{
				elements.Add(mDAG.GetUndef(type.Scalar));
				continue;
			}
			let isFirst = index < sourceCount;
			elements.Add(mDAG.GetNode(ISD.EXTRACT_VECTOR_ELT, loc, type.Scalar, isFirst ? first : second,
				mDAG.GetVectorIdxConstant((uint64)(isFirst ? index : (index - sourceCount)), loc)));
		}
		SetValue(inst, mDAG.GetBuildVector(type, loc, elements));
	}

	// Aggregates

	void VisitInsertValue(ValueIndexInst inst)
	{
		let aggregate = inst.GetOperand(0), element = inst.GetOperand(1);
		let types = scope List<EVT>(), elementTypes = scope List<EVT>();
		CodeGenAnalysis.ComputeValueVTs(TLI, Layout, inst.mType, types);
		CodeGenAnalysis.ComputeValueVTs(TLI, Layout, element.mType, elementTypes);
		if (types.IsEmpty)
		{
			SetValue(inst, mDAG.GetUndef(MVT.Other));
			return;
		}
		let start = CodeGenAnalysis.ComputeLinearIndex(inst.mType, inst.mIndices);
		let whole = GetValue(aggregate);
		let part = elementTypes.IsEmpty ? SDValue() : GetValue(element);
		let values = scope List<SDValue>(types.Count);
		for (int i < types.Count)
		{
			if ((i >= start) && (i < start + elementTypes.Count))
				values.Add((element is UndefValue) ? mDAG.GetUndef(types[i]) : Part(part, i - start));
			else
				values.Add((aggregate is UndefValue) ? mDAG.GetUndef(types[i]) : Part(whole, i));
		}
		SetValues(inst, types, values);
	}

	void VisitExtractValue(ValueIndexInst inst)
	{
		let aggregate = inst.GetOperand(0);
		let types = scope List<EVT>();
		CodeGenAnalysis.ComputeValueVTs(TLI, Layout, inst.mType, types);
		if (types.IsEmpty)
		{
			SetValue(inst, mDAG.GetUndef(MVT.Other));
			return;
		}
		let start = CodeGenAnalysis.ComputeLinearIndex(aggregate.mType, inst.mIndices);
		let whole = GetValue(aggregate);
		let values = scope List<SDValue>(types.Count);
		for (int i < types.Count)
		{
			let part = Part(whole, start + i);
			values.Add((aggregate is UndefValue) ? mDAG.GetUndef(part.Type) : part);
		}
		SetValues(inst, types, values);
	}

	void VisitFreeze(Instruction inst)
	{
		let types = scope List<EVT>();
		CodeGenAnalysis.ComputeValueVTs(TLI, Layout, inst.mType, types);
		if (types.IsEmpty)
			return;
		let value = GetValue(inst.GetOperand(0));
		let values = scope List<SDValue>(types.Count);
		for (int i < types.Count)
			values.Add(mDAG.GetNode(ISD.FREEZE, Loc, types[i], Part(value, i)));
		SetValues(inst, types, values);
	}

	// Addresses

	void VisitGetElementPtr(User inst)
	{
		// The operand may be a scalar pointer although the result is a vector.
		let pointer = inst.GetOperand(0);
		let addressSpace = pointer.mType.ScalarType.AddressSpace;
		var address = GetValue(pointer);
		let loc = Loc;
		let noWrap = inst.GEPFlags;
		let isVector = inst.mType.IsVector;
		let count = isVector ? (int)inst.mType.NumElements : 0;
		let isScalable = inst.mType.IsScalable;
		// Without a wrap of the signed offset, adding a nonnegative one does not wrap at all.
		SDNodeFlags ConstantFlags(bool isNonNegative) => SDNodeFlags.None.With(.NoUnsignedWrap, noWrap.HasNoUnsignedWrap || (isNonNegative && noWrap.HasNoUnsignedSignedWrap))
			.With(.InBounds, noWrap.IsInBounds);

		for (var step = GepTypes.GepTypeBegin(inst); step != GepTypes.GepTypeEnd(inst); step++)
		{
			let index = step.Operand;
			if (step.IsStruct)
			{
				let field = (int)((Constant)index).UniqueInteger.ZExtValue;
				if (field != 0)
				{
					let offset = Layout.GetStructLayout(step.StructType).mOffsets[field];
					address = mDAG.GetMemBasePlusOffset(address, mDAG.GetConstant(offset, loc, address.Type), loc, ConstantFlags((int64)offset >= 0));
				}
				continue;
			}

			// Offsets have the width of an index of the address space, which may be less than that of a pointer.
			let indexBits = Layout.IndexBits(addressSpace);
			let stride = step.GetSequentialElementStride(Layout);
			let scale = APInt(indexBits, stride.mSize);
			var constant = index as Constant;
			if ((constant != null) && constant.mType.IsVector)
				constant = constant.GetSplatValue();
			let number = constant as ConstantInt;
			if ((number != null) && number.mValue.IsZero)
				continue;
			if ((number != null) && !stride.IsScalable)
			{
				let offset = scale * number.mValue.SExtOrTrunc(indexBits);
				let indexVT = EVT.Integer(indexBits);
				var offsetNode = mDAG.GetConstant(offset, loc, address.Type.IsVector ? EVT.Vector(indexVT, count, isScalable) : indexVT);
				offsetNode = mDAG.GetSExtOrTrunc(offsetNode, loc, address.Type);
				address = mDAG.GetMemBasePlusOffset(address, offsetNode, loc, ConstantFlags(!offset.IsNegative));
				continue;
			}

			var indexNode = GetValue(index);
			if (indexNode.Type.IsVector != address.Type.IsVector)
			{
				if (address.Type.IsVector)
					indexNode = mDAG.GetSplat(EVT.Vector(indexNode.Type, count, isScalable), loc, indexNode);
				else
					address = mDAG.GetSplat(EVT.Vector(address.Type, count, isScalable), loc, address);
			}
			indexNode = mDAG.GetSExtOrTrunc(indexNode, loc, address.Type);
			let scaleFlags = SDNodeFlags.None.With(.NoSignedWrap, noWrap.HasNoUnsignedSignedWrap).With(.NoUnsignedWrap, noWrap.HasNoUnsignedWrap);
			if (stride.IsScalable)
			{
				let scalarVT = address.Type.Scalar;
				var vscale = mDAG.GetNode(ISD.VSCALE, loc, scalarVT, mDAG.GetConstant(scale.ZExtValue, loc, scalarVT));
				if (address.Type.IsVector)
					vscale = mDAG.GetSplatVector(address.Type, loc, vscale);
				indexNode = mDAG.GetNode(ISD.MUL, loc, address.Type, indexNode, vscale, scaleFlags);
			}
			else if (scale.IsPowerOf2)
			{
				if (!scale.IsOne)
					indexNode = mDAG.GetNode(ISD.SHL, loc, address.Type, indexNode, mDAG.GetShiftAmountConstant((uint64)scale.LogBase2, address.Type, loc), scaleFlags);
			}
			else
				indexNode = mDAG.GetNode(ISD.MUL, loc, address.Type, indexNode, mDAG.GetConstant(scale.ZExtValue, loc, indexNode.Type), scaleFlags);
			address = mDAG.GetMemBasePlusOffset(address, indexNode, loc,
				SDNodeFlags.None.With(.NoUnsignedWrap, noWrap.HasNoUnsignedWrap).With(.InBounds, noWrap.IsInBounds));
		}

		if (isVector && !address.Type.IsVector)
			address = mDAG.GetSplat(EVT.Vector(address.Type, count, isScalable), loc, address);
		let pointerVT = TLI.GetPointerTy(Layout, addressSpace);
		let memoryVT = TLI.GetPointerMemTy(Layout, addressSpace);
		if ((memoryVT != pointerVT) && !noWrap.IsInBounds)
			address = mDAG.GetPtrExtendInReg(address, loc, isVector ? EVT.Vector(memoryVT, count, isScalable) : EVT(memoryVT));
		SetValue(inst, address);
	}

	/// Those with a constant size have a place in the frame already.
	void VisitAlloca(AllocaInst inst)
	{
		if (mFuncInfo.mStaticAllocaMap.ContainsKey(inst))
			return;
		let loc = Loc;
		let type = inst.mAllocatedType;
		var alignment = Math.Max(Layout.PreferredAlign(type), inst.mAlign);
		var bytes = GetValue(inst.GetOperand(0));
		let pointerVT = EVT(TLI.GetPointerTy(Layout, inst.mType.AddressSpace));
		if (bytes.Type != pointerVT)
			bytes = mDAG.GetZExtOrTrunc(bytes, loc, pointerVT);
		let size = mDAG.GetTypeSize(loc, MVT.i64, (int)Layout.AllocSize(type), type.IsScalable);
		bytes = mDAG.GetNode(ISD.MUL, loc, pointerVT, bytes, mDAG.GetZExtOrTrunc(size, loc, pointerVT));

		// The stack pointer always has this alignment. Only more than that needs work.
		let stackAlign = MF.mFrameLowering.mStackAlign;
		if (alignment <= stackAlign)
			alignment = 0;
		let mask = stackAlign - 1;
		bytes = mDAG.GetNode(ISD.ADD, loc, pointerVT, bytes, mDAG.GetConstant(mask, loc, pointerVT), .NoUnsignedWrap);
		bytes = mDAG.GetNode(ISD.AND, loc, pointerVT, bytes, mDAG.GetSignedConstant(~(int64)mask, loc, pointerVT));
		let result = mDAG.GetNode(ISD.DYNAMIC_STACKALLOC, loc, mDAG.GetVTList(pointerVT, MVT.Other),
			SDValue[?](GetRoot(), bytes, mDAG.GetConstant(alignment, loc, pointerVT)));
		SetValue(inst, result);
		mDAG.SetRoot(result.GetValue(1));
	}

	// Ranges

	static ConstantRange? GetRange(Instruction inst)
	{
		if (let range = (inst as CallBase)?.Range)
			return range;
		let node = inst.GetMetadata((.)MDKind.Range);
		return (node != null) ? ConstantRange.GetConstantRangeFromMetadata(node) : null;
	}

	/// Says in the graph what !range or a range attribute says, if the range starts at zero.
	SDValue LowerRangeToAssertZExt(Instruction inst, SDValue value)
	{
		let known = GetRange(inst);
		if (!known.HasValue)
			return value;
		let range = known.Value;
		if (range.IsFullSet || range.IsEmptySet || range.IsUpperWrapped || !range.UnsignedMin.IsZero)
			return value;
		let bits = Math.Max(range.UnsignedMax.ActiveBits, 1);
		let loc = Loc;
		return ReplaceFirstResult(value, mDAG.GetNode(ISD.AssertZext, loc, value.Type, value, mDAG.GetValueType(EVT.Integer(bits))), loc);
	}

	/// Merges a new first value with the other values of a node.
	SDValue ReplaceFirstResult(SDValue value, SDValue first, SDLoc loc)
	{
		if (value.mNode.NumValues == 1)
			return first;
		let values = scope List<SDValue>();
		values.Add(first);
		for (int i = 1; i < value.mNode.NumValues; i++)
			values.Add(value.GetValue(i));
		return mDAG.GetMergeValues(values, loc);
	}
}
