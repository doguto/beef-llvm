// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the functions for debug records in llvm/lib/Transforms/Utils/Local.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using static BeefLLVM.IR.InstCast;
using static BeefLLVM.IR.GepTypes;

namespace BeefLLVM.Transforms.Utils;

extension Local
{
	const int cMaxDebugArgs = 16;
	const int cMaxExpressionSize = 128;

	/// An expression that stands for the constant itself, or null.
	public static MDNode GetExpressionForConstant(Constant constant, IRType type)
	{
		let context = constant.Context;
		MDNode Create(uint64 value) => DIExpr.Get(context, scope uint64[](DIExpr.cConstu, value, 0x9F));
		MDNode CreateInt(ConstantInt number)
		{
			if (number.mValue.Width == 1)
				return Create(number.mValue.ZExtValue);
			return (number.mValue.SignificantBits <= 64) ? Create((uint64)number.mValue.SExtValue) : null;
		}
		if (let number = constant as ConstantInt)
			return CreateInt(number);
		let float = constant as ConstantFP;
		if ((float != null) && type.IsFloatingPoint && (type.ScalarSizeInBits <= 64))
			return Create(float.mValue.mBits.ZExtValue);
		if (!type.IsPointer)
			return null;
		if (constant is ConstantPointerNull)
			return Create(0);
		let expr = constant as ConstantExpr;
		if ((expr != null) && (expr.mOpcode == .IntToPtr) && (let number = expr.GetOperand(0) as ConstantInt))
			return CreateInt(number);
		return null;
	}

	/// Lets debug records that refer to an instruction that is about to go describe the same value by its operands, or say
	/// that the value is lost.
	public static void SalvageDebugInfo(Instruction inst)
	{
		if (!inst.mHasMetadata)
			return;
		let records = DebugInfo.FindUsers(inst, .. scope .());
		if (!records.IsEmpty)
			SalvageDebugInfo(inst, records);
	}

	static void SalvageAssignAddress(DbgRecord record, Instruction inst)
	{
		let values = scope List<Value>();
		let ops = scope List<uint64>();
		let replacement = GetSalvageOps(inst, 0, ops, values);
		if (replacement == null)
			return;
		if (values.IsEmpty)
		{
			let expression = DIExpr.FoldConstantMath(DIExpr.AppendOpsToArg(record.AddressExpression, ops, 0, false));
			record.SetArg(4, inst.Context.GetValueMetadata(replacement));
			record.SetArg(5, expression);
		}
		else
			record.SetArg(4, inst.Context.GetValueMetadata(inst.Context.GetPoison(inst.mType)));
	}

	public static void SalvageDebugInfo(Instruction inst, List<DbgRecord> records)
	{
		let context = inst.Context;
		bool salvaged = false;
		for (let record in records)
		{
			if (record.IsAssign)
			{
				if ((record.Address as ValueAsMetadata)?.Value == inst)
				{
					SalvageAssignAddress(record, inst);
					salvaged = true;
				}
				if (!record.GetLocationValues(.. scope .()).Contains(inst))
					continue;
			}
			// Declarations describe where the variable lies, so the result is not a value.
			let stackValue = !record.IsDeclare;
			let locations = record.GetLocationValues(.. scope .());
			let values = scope List<Value>();
			Value replacement = null;
			var expression = record.Expression;
			for (int i < locations.Count)
			{
				if (locations[i] != inst)
					continue;
				let ops = scope List<uint64>();
				replacement = GetSalvageOps(inst, DIExpr.GetNumLocationOperands(expression), ops, values);
				if (replacement == null)
					break;
				expression = DIExpr.AppendOpsToArg(expression, ops, (.)i, stackValue);
			}
			if (replacement == null)
				break;
			expression = DIExpr.FoldConstantMath(expression);
			let address = record.IsAssign ? record.Address : null;
			record.ReplaceLocationValue(inst, replacement);
			// Only the value changes here.
			if ((address != null) && (record.Address != address))
				record.SetArg(4, address);
			let fits = DIExpr.GetNumElements(expression) <= cMaxExpressionSize;
			if (values.IsEmpty && fits)
				record.SetArg(2, expression);
			else if (!record.IsDeclare && fits && (locations.Count + values.Count <= cMaxDebugArgs))
			{
				record.SetArg(2, expression);
				let list = context.CreateArgList();
				for (let value in record.GetLocationValues(.. scope .()))
					list.mArgs.Add(context.GetValueMetadata(value));
				for (let value in values)
					list.mArgs.Add(context.GetValueMetadata(value));
				record.SetArg(0, list);
			}
			else
				record.KillLocation();
			salvaged = true;
		}
		if (salvaged)
			return;
		for (let record in records)
			record.KillLocation();
	}

	/// The operand that inst can be computed from, with the operations for that and further values they need, or null.
	/// numLocations is the number of locations that the expression has so far.
	public static Value GetSalvageOps(Instruction inst, uint64 numLocations, List<uint64> ops, List<Value> values)
	{
		let layout = inst.DataLayout;
		let from = (inst.NumOperands > 0) ? inst.GetOperand(0) : null;
		if (inst.mOpcode.IsCast)
		{
			var fromType = from.mType, type = inst.mType;
			if (IsNoopCast(inst, layout))
				return from;
			if (type.IsPointer)
				type = layout.GetIntPtrType(type);
			switch (inst.mOpcode)
			{
			case .Trunc, .SExt, .ZExt, .IntToPtr, .PtrToInt:
			default: return null;
			}
			if (type.IsVector)
				return null;
			if (fromType.IsPointer)
				fromType = layout.GetIntPtrType(fromType);
			DIExpr.AppendExtOps(ops, fromType.ScalarSizeInBits, type.ScalarSizeInBits, inst.mOpcode == .SExt);
			return from;
		}
		if (let gep = inst as GetElementPtrInst)
			return GetSalvageOpsForGEP(gep, layout, numLocations, ops, values);
		if (!inst.mOpcode.IsBinaryOp && (inst.mOpcode != .ICmp))
			// Loads are not salvaged, since the memory may change.
			return null;

		let constant = inst.GetOperand(1) as ConstantInt;
		if ((constant != null) && (constant.mValue.Width > 64))
			return null;
		if (constant != null)
		{
			let value = constant.mValue.SExtValue;
			if ((inst.mOpcode == .Add) || (inst.mOpcode == .Sub))
			{
				DIExpr.AppendOffset(ops, (inst.mOpcode == .Add) ? value : 0 &- value);
				return from;
			}
			let isSigned = (inst.mOpcode == .ICmp) && ((CmpInst)inst).mPredicate.IsSigned;
			ops.Add(isSigned ? DIExpr.cConsts : DIExpr.cConstu);
			ops.Add((.)value);
		}
		else
		{
			var number = numLocations;
			if (number == 0)
			{
				ops.AddRange(scope uint64[](DIExpr.cArg, 0));
				number = 1;
			}
			ops.AddRange(scope uint64[](DIExpr.cArg, number));
			values.Add(inst.GetOperand(1));
		}
		let op = GetDwarfOp(inst);
		if (op == 0)
			return null;
		ops.Add(op);
		return from;
	}

	static uint64 GetDwarfOp(Instruction inst)
	{
		switch (inst.mOpcode)
		{
		case .Add: return DIExpr.cPlus;
		case .Sub: return DIExpr.cMinus;
		case .Mul: return DIExpr.cMul;
		case .SDiv: return DIExpr.cDiv;
		case .SRem: return DIExpr.cMod;
		case .Or: return DIExpr.cOr;
		case .And: return DIExpr.cAnd;
		case .Xor: return DIExpr.cXor;
		case .Shl: return DIExpr.cShl;
		case .LShr: return DIExpr.cShr;
		case .AShr: return DIExpr.cShra;
		case .ICmp:
			switch (((CmpInst)inst).mPredicate)
			{
			case .IEQ: return DIExpr.cEq;
			case .INE: return DIExpr.cNe;
			case .IUGT, .ISGT: return DIExpr.cGt;
			case .IUGE, .ISGE: return DIExpr.cGe;
			case .IULT, .ISLT: return DIExpr.cLt;
			case .IULE, .ISLE: return DIExpr.cLe;
			default: return 0;
			}
		default: return 0;
		}
	}

	static Value GetSalvageOpsForGEP(GetElementPtrInst gep, DataLayout layout, uint64 numLocations, List<uint64> ops, List<Value> values)
	{
		var number = numLocations;
		let width = layout.IndexBits(gep.mType.AddressSpace);
		if (gep.mType.IsVector)
			return null;
		let scales = scope List<(Value mValue, uint64 mScale)>();
		uint64 offset = 0;
		var step = GepTypeBegin(gep);
		for (int i = 1; i < gep.NumOperands; i++)
		{
			let index = gep.GetOperand(i);
			let isStruct = step.IsStruct;
			let isScalable = step.IndexedType.IsScalable;
			if (let constant = index as ConstantInt)
			{
				if (!constant.mValue.IsZero)
				{
					if (isScalable)
						return null;
					if (isStruct)
						offset &+= layout.GetStructLayout(step.StructType).mOffsets[(int)constant.ZExtValue];
					else
						offset &+= (uint64)constant.mValue.SExtOrTrunc(width).SExtValue &* step.GetSequentialElementStride(layout).KnownMinValue;
				}
			}
			else
			{
				if (isStruct || isScalable)
					return null;
				let stride = step.GetSequentialElementStride(layout).KnownMinValue;
				if (stride != 0)
				{
					bool found = false;
					for (var scale in ref scales)
					{
						if (scale.mValue == index)
						{
							scale.mScale += stride;
							found = true;
						}
					}
					if (!found)
						scales.Add((index, stride));
				}
			}
			step++;
		}
		if (!scales.IsEmpty && (number == 0))
		{
			ops.AddRange(scope uint64[](DIExpr.cArg, 0));
			number = 1;
		}
		for (let scale in scales)
		{
			values.Add(scale.mValue);
			ops.AddRange(scope uint64[](DIExpr.cArg, number++, DIExpr.cConstu, scale.mScale, DIExpr.cMul, DIExpr.cPlus));
		}
		DIExpr.AppendOffset(ops, APInt(width, offset, false).SExtValue);
		return gep.GetOperand(0);
	}

	// Replacement by another value

	/// Moves debug users of from to another value that exists behind domPoint. An expression is made for each; if that is
	/// null, the record stays as it is.
	static bool RewriteDebugUsers(Instruction from, Value to, Instruction domPoint, DominatorTree tree, delegate MDNode(DbgRecord record) rewrite)
	{
		let records = DebugInfo.FindUsers(from, .. scope .());
		if (records.IsEmpty)
			return false;
		bool changed = false;
		let undominated = scope HashSet<DbgRecord>();
		if (to is Instruction)
		{
			bool isNext = from.mNext == domPoint;
			for (let record in records)
			{
				let marked = record.mInst;
				if (isNext && (marked == domPoint) && (domPoint.mNext != null))
				{
					// A record between both keeps its place among the updates when it moves behind.
					record.Untrack();
					marked.mDbgRecords.Remove(record);
					domPoint.mNext.AddDbgRecord(record, true);
					changed = true;
				}
				else if (!tree.Dominates(domPoint, marked))
					undominated.Add(record);
			}
		}
		for (let record in records)
		{
			if (undominated.Contains(record))
				continue;
			let expression = rewrite(record);
			if (expression == null)
				continue;
			record.ReplaceLocationValue(from, to);
			record.SetArg(2, expression);
			changed = true;
		}
		if (!undominated.IsEmpty)
		{
			SalvageDebugInfo(from);
			changed = true;
		}
		return changed;
	}

	static bool IsBitCastSemanticsPreserving(DataLayout layout, IRType from, IRType to)
	{
		if (from == to)
			return true;
		return (from.IsInteger || from.IsPointer) && (to.IsInteger || to.IsPointer) && (layout.SizeInBits(from) == layout.SizeInBits(to))
			&& !layout.IsNonIntegralPointerType(from) && !layout.IsNonIntegralPointerType(to);
	}

	/// Points the debug users of from to a value of maybe another type. Those that domPoint does not dominate are salvaged.
	public static bool ReplaceAllDbgUsesWith(Instruction from, Value to, Instruction domPoint, DominatorTree tree)
	{
		if (!from.mHasMetadata)
			return false;
		let fromType = from.mType, toType = to.mType;
		if (IsBitCastSemanticsPreserving(from.DataLayout, fromType, toType))
			return RewriteDebugUsers(from, to, domPoint, tree, scope (record) => record.Expression);
		if (!fromType.IsInteger || !toType.IsInteger)
			return false;
		let fromBits = fromType.BitWidth, toBits = toType.BitWidth;
		// Debuggers look only at the low bits of a wider value.
		if (fromBits < toBits)
			return RewriteDebugUsers(from, to, domPoint, tree, scope (record) => record.Expression);
		return RewriteDebugUsers(from, to, domPoint, tree, scope (record) =>
			{
				let isSigned = DebugInfo.IsVariableSigned(record.Variable);
				return isSigned.HasValue ? DIExpr.AppendExt(record.Expression, toBits, fromBits, isSigned.Value) : null;
			});
	}

	public static void ReplaceDbgUsesWithUndef(Instruction inst)
	{
		for (let record in DebugInfo.FindUsers(inst, .. scope .()))
			record.KillLocation();
	}

	/// The source location for an instruction that replaces two.
	public static void ApplyMergedLocation(Instruction inst, MDNode a, MDNode b)
	{
		inst.DebugLoc = DebugInfo.GetMergedLocation(a, b);
	}

	static bool IsNoopCast(Instruction inst, DataLayout layout)
	{
		let from = inst.GetOperand(0).mType, to = inst.mType;
		switch (inst.mOpcode)
		{
		case .BitCast: return true;
		case .PtrToInt: return to.ScalarSizeInBits == layout.PointerBits(from.AddressSpace);
		case .PtrToAddr: return to.ScalarSizeInBits == layout.IndexBits(from.AddressSpace);
		case .IntToPtr: return from.ScalarSizeInBits == layout.PointerBits(to.AddressSpace);
		default: return false;
		}
	}
}

static class LocalDebugInfo
{
	/// The expression with the variable's address followed by a dereference.
	static MDNode AppendDeref(MDNode expression)
	{
		let elements = DIExpr.GetElements(expression, .. scope .());
		int position = 0;
		while ((position < elements.Count) && (elements[position] != DIExpr.cStackValue) && (elements[position] != DIExpr.cFragment))
			position += DIExpr.SizeAt(elements, position);
		elements.Insert(position, DIExpr.cDeref);
		return DIExpr.Get(expression.mContext, elements);
	}

	/// Replaces the declaration of scalar variables in memory by records of the value at each load and store. Those allow
	/// tracking a variable even if it is not stored on the stack. Later passes will attempt to elide the stack slot.
	public static bool LowerDbgDeclare(IRFunction func)
	{
		let declares = scope List<DbgRecord>();
		for (let block in func.Blocks)
		{
			for (let inst in block.Instructions)
			{
				if (!inst.HasDbgRecords)
					continue;
				for (let record in inst.mDbgRecords)
				{
					if (record.IsDeclare)
						declares.Add(record);
				}
			}
		}

		bool changed = false;
		for (let record in declares)
			changed |= LowerDbgDeclare(record);
		if (changed)
		{
			let ids = DebugInfo.GetLinkedIDs(func, .. scope .());
			for (let block in func.Blocks)
				BasicBlockUtils.RemoveRedundantDbgRecords(block, ids);
		}
		return changed;
	}

	static bool LowerDbgDeclare(DbgRecord record)
	{
		let alloca = record.LocationValue as AllocaInst;
		if ((alloca == null) || alloca.IsArrayAllocation || alloca.mAllocatedType.IsArray || alloca.mAllocatedType.IsStruct)
			return false;

		// A volatile load/store means that the alloca can't be elided anyway.
		for (let user in alloca.Users)
		{
			let access = user as MemoryInst;
			if ((access != null) && ((access.mOpcode == .Load) || (access.mOpcode == .Store)) && access.IsVolatile)
				return false;
		}

		let worklist = scope List<Value>();
		worklist.Add(alloca);
		while (!worklist.IsEmpty)
		{
			let value = worklist.PopBack();
			for (let use in value.Uses)
			{
				let user = use.mUser as Instruction;
				switch (user.mOpcode)
				{
				case .Store:
					if (user.GetOperand(1) == value)
						DebugInfo.ConvertDeclare(record, (MemoryInst)user);
				case .Load:
					if (DebugInfo.CoversFragment(user.mType, record))
						DebugInfo.InsertValue(user, record, record.Expression, user.mNext, true);
				case .Call:
					// This is a call by-value or some other instruction that takes a
					// pointer to the variable. Insert a *value* record that describes
					// the variable by dereferencing the alloca.
					let id = ((CallBase)user).IntrinsicID;
					if ((id != .LifetimeStart) && (id != .LifetimeEnd))
						DebugInfo.InsertValue(alloca, record, AppendDeref(record.Expression), user, false);
				case .BitCast:
					if (user.mType.IsPointer)
						worklist.Add(user);
				default:
				}
			}
		}
		record.EraseFromParent();
		return true;
	}
}
