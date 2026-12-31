// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/CallPromotionUtils.cpp and getFunctionAtVTableOffset of llvm/lib/Analysis/TypeMetadataUtils.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

/// Makes indirect calls direct.
static class CallPromotion
{
	/// Why the call cannot call the function, or null.
	public static StringView? GetObstacle(CallBase call, IRFunction callee)
	{
		let layout = callee.mModule.mDataLayout;
		let type = callee.FunctionType;
		if ((call.mType != type.ReturnType) && !Instruction.IsBitOrNoopPointerCastable(type.ReturnType, call.mType, layout))
			return "Return type mismatch";
		let numParams = type.NumParams;
		if ((call.mNumArgs != numParams) && !type.mVarArg)
			return "The number of arguments mismatch";
		for (int i < numParams)
		{
			if (callee.mAttributes.HasParam(i, .ByVal) != call.mAttributes.HasParam(i, .ByVal))
				return "byval mismatch";
			if (callee.mAttributes.HasParam(i, .InAlloca) != call.mAttributes.HasParam(i, .InAlloca))
				return "inalloca mismatch";
			let formal = type.GetParam(i), actual = call.GetOperand(i).mType;
			if (formal == actual)
				continue;
			if (!Instruction.IsBitOrNoopPointerCastable(actual, formal, layout))
				return "Argument type mismatch";
			if (call.IsMustTailCall && (!formal.IsPointer || !actual.IsPointer || (formal.AddressSpace != actual.AddressSpace)))
				return "Musttail call Argument type mismatch";
		}
		for (int i = numParams; i < call.mNumArgs; i++)
		{
			if (call.ParamHasAttr(i, .StructRet))
				return "SRet arg to vararg function";
		}
		return null;
	}

	/// Goes before an instruction, or to the beginning of a block after its phis.
	static Instruction Cast(Value value, IRType type, Instruction before)
	{
		let cast = Instruction.CreateBitOrPointerCast(value, type);
		cast.InsertBefore(before);
		return cast;
	}

	/// Calls the function, with casts where types differ.
	public static void Promote(CallBase call, IRFunction callee)
	{
		call.SetCalledOperand(callee);
		// Both describe where an indirect call goes.
		call.SetMetadata((.)MDKind.Prof, null);
		call.SetMetadata((.)MDKind.Callees, null);
		let type = callee.FunctionType;
		if (call.mFunctionType == type)
			return;
		let context = callee.mModule.mContext;
		let oldType = call.mType, newType = type.ReturnType;
		call.mFunctionType = type;
		call.mType = newType;
		for (int i < type.NumParams)
		{
			let arg = call.GetOperand(i);
			let formal = type.GetParam(i);
			if (arg.mType == formal)
				continue;
			call.SetOperand(i, Cast(arg, formal, call));
			let set = Verifier.WithoutTypeIncompatible(call.mAttributes.GetParam(i), formal, true, context);
			if (set == null)
			{
				call.mAttributes.SetParam(i, null);
				continue;
			}
			let builder = scope AttrBuilder();
			builder.AddAll(set);
			for (let kind in AttrKind[?](.ByVal, .InAlloca))
			{
				if (set.Get(kind) != null)
					builder.Add(callee.mAttributes.GetParam(i).Get(kind));
			}
			call.mAttributes.SetParam(i, builder.IsEmpty ? null : builder.Build(context));
		}
		if (oldType.IsVoid || (oldType == newType))
			return;
		let uses = scope List<Use*>();
		for (let use in call.Uses)
			uses.Add(use);
		Instruction before = call.mNext;
		if (call.mOpcode == .Invoke)
			before = BasicBlockUtils.SplitEdge(call.mParent, call.NormalDest).mFirst;
		let cast = Cast(call, oldType, before);
		for (let use in uses)
			((User)use.mUser).SetOperand(use.OperandIndex, cast);
		call.mAttributes.mRet = Verifier.WithoutTypeIncompatible(call.mAttributes.mRet, newType, true, context);
	}

	/// What a constant has at an offset. Differences from the global that contains it stand for their minuend.
	static Constant GetPointerAt(Constant constant, uint64 offset, DataLayout layout, GlobalVariable container)
	{
		var constant;
		if (let wrapper = constant as GlobalWrapper)
		{
			if (wrapper.mKind == .DSOLocalEquivalent)
				constant = (Constant)wrapper.GetOperand(0);
		}
		if (constant.mType.IsPointer)
			return (offset == 0) ? constant : null;
		if (constant is ConstantAggregate)
		{
			let type = constant.mType;
			if (type.IsStruct)
			{
				let fields = layout.GetStructLayout(type);
				if (offset >= (uint64)fields.mSize)
					return null;
				int index = constant.NumOperands - 1;
				while ((index > 0) && ((uint64)fields.mOffsets[index] > offset))
					index--;
				return GetPointerAt((Constant)constant.GetOperand(index), offset - (uint64)fields.mOffsets[index], layout, container);
			}
			if (type.IsArray)
			{
				let size = (uint64)layout.AllocSize(type.ElementType);
				if ((size == 0) || (offset / size >= (uint64)constant.NumOperands))
					return null;
				return GetPointerAt((Constant)constant.GetOperand((int)(offset / size)), offset % size, layout, container);
			}
			return null;
		}
		if (let number = constant as ConstantInt)
			return ((offset == 0) && number.IsNullValue) ? constant : null;
		if (let expr = constant as ConstantExpr)
		{
			switch (expr.mOpcode)
			{
			case .Trunc, .PtrToInt: return GetPointerAt((Constant)expr.GetOperand(0), offset, layout, container);
			case .Sub:
				var origin = GetPointerAt((Constant)expr.GetOperand(1), 0, layout, container);
				if (((origin as ConstantExpr)?.mOpcode ?? .Sub) == .GetElementPtr)
					origin = (Constant)origin.GetOperand(0);
				return (origin == container) ? GetPointerAt((Constant)expr.GetOperand(0), offset, layout, container) : null;
			default:
			}
		}
		return null;
	}

	public static IRFunction GetFunctionInTable(GlobalVariable table, uint64 offset)
	{
		let pointer = GetPointerAt((Constant)table.Initializer, offset, table.mModule.mDataLayout, table)?.StripPointerCasts();
		if (let alias = pointer as GlobalIndirect)
			return alias.mIsIFunc ? null : alias.Target as IRFunction;
		return pointer as IRFunction;
	}

	/// A call through the table of an object that was just constructed on the stack.
	public static bool TryPromote(CallBase call)
	{
		let layout = call.Func.mModule.mDataLayout;
		static Value Strip(Value pointer, DataLayout layout, out APInt offset)
		{
			offset = APInt(layout.IndexBits(pointer.mType.AddressSpace), 0);
			return pointer.StripAndAccumulateConstantOffsets(layout, ref offset, true);
		}
		let entry = call.Callee as MemoryInst;
		if ((entry == null) || (entry.mOpcode != .Load))
			return false;
		let tableLoad = Strip(entry.Pointer, layout, var tableOffset) as MemoryInst;
		if ((tableLoad == null) || (tableLoad.mOpcode != .Load))
			return false;
		if (!(Strip(tableLoad.Pointer, layout, let objectOffset) is AllocaInst) || !objectOffset.IsZero)
			return false;
		let tablePointer = Loads.FindLoadedValueSimply(tableLoad);
		if ((tablePointer == null) || !tablePointer.mType.IsPointer)
			return false;
		let table = Strip(tablePointer, layout, let globalOffset) as GlobalVariable;
		if ((table == null) || !table.mIsConstant || !table.HasDefinitiveInitializer)
			return false;
		tableOffset += globalOffset;
		if (tableOffset.ActiveBits > 64)
			return false;
		let callee = GetFunctionInTable(table, tableOffset.ZExtValue);
		if ((callee == null) || GetObstacle(call, callee).HasValue)
			return false;
		Promote(call, callee);
		return true;
	}
}
