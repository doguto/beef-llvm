// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of predictUseListOrder in llvm/lib/Bitcode/Writer/ValueEnumerator.cpp
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.Bitcode;

/// Simulates the order in which a reader creates uses, to find the values whose use lists it would get wrong.
class UseListPrediction
{
	ValueEnumerator mEnumerator;
	/// Position in reading order, starting at one, and whether the value was looked at.
	Dictionary<Value, (int mId, bool mIsDone)> mOrder = new .() ~ delete _;
	int mLastGlobalId;

	public static void Run(ValueEnumerator enumerator, Module module)
	{
		let prediction = scope UseListPrediction();
		prediction.mEnumerator = enumerator;
		prediction.OrderModule(module);
		prediction.Predict(module);
	}

	int GetId(Value value)
	{
		mOrder.TryGetValue(value, let entry);
		return entry.mId;
	}

	/// Calls visit for the operands upstream has.
	void VisitOperands(Constant constant, delegate void(Value) visit)
	{
		if (ValueEnumerator.IsDataSequence(constant))
			return;
		if (let func = constant as IRFunction)
		{
			let data = scope List<Constant>();
			mEnumerator.GetFunctionData(func, data);
			for (let operand in data)
				visit(operand);
			return;
		}
		for (int i < constant.NumOperands)
		{
			let operand = constant.GetOperand(i);
			if (operand != null)
				visit(mEnumerator.Lower(operand));
		}
		if (let expr = constant as ConstantExpr)
		{
			if (expr.mMask != null)
				visit(mEnumerator.GetMask(expr.mType, expr.mMask));
		}
	}

	void Order(Value value)
	{
		if (GetId(value) != 0)
			return;
		if (value is Constant)
		{
			VisitOperands((Constant)value, scope (operand) =>
				{
					if (!(operand is BasicBlock) && !(operand is GlobalValue))
						Order(operand);
				});
		}
		mOrder[value] = (mOrder.Count + 1, false);
	}

	static void VisitMetadata(Metadata metadata, delegate void(Value) visit)
	{
		if (let value = metadata as ValueAsMetadata)
			visit(value.Value);
		else if (let list = metadata as DIArgList)
		{
			for (let arg in list.mArgs)
				visit(arg.Value);
		}
	}

	static void VisitDebugRecords(Instruction inst, delegate void(Value) visit)
	{
		if (inst.mDbgRecords == null)
			return;
		for (let record in inst.mDbgRecords)
		{
			if (record.mKind == "label")
				continue;
			VisitMetadata(record.mArgs[0], visit);
			if (record.mKind == "assign")
				VisitMetadata(record.mArgs[4], visit);
		}
	}

	void OrderModule(Module module)
	{
		void OrderReversed<T>(List<T> globals) where T : GlobalValue
		{
			for (int i = globals.Count - 1; i >= 0; i--)
				Order(globals[i]);
		}
		OrderReversed(module.mGlobals);
		OrderReversed(module.mAliases);
		OrderReversed(module.mIFuncs);
		OrderReversed(module.mFunctions);
		mLastGlobalId = mOrder.Count;

		delegate void(Value) orderConstant = scope (value) =>
			{
				if ((value is Constant) || (value is InlineAsm))
					Order(mEnumerator.Lower(value));
			};
		let operands = scope List<Value>();
		for (let func in module.mFunctions)
		{
			for (let block in func.Blocks)
				Order(block);
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					VisitDebugRecords(inst, orderConstant);
					for (int i < inst.NumOperands)
					{
						if (let metadata = inst.GetOperand(i) as MetadataAsValue)
							VisitMetadata(metadata.mMetadata, orderConstant);
					}
				}
			}
			if (func.IsDeclaration)
				continue;
			for (let arg in func.mArgs)
				Order(arg);
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					operands.Clear();
					mEnumerator.GetOperands(inst, operands);
					for (let operand in operands)
						orderConstant(operand);
					if (let shuffle = inst as ShuffleVectorInst)
						Order(mEnumerator.GetMask(shuffle.mType, shuffle.mMask));
					if (inst.mOpcode == .Switch)
					{
						for (int i = 2; i < inst.NumOperands; i += 2)
							Order(inst.GetOperand(i));
					}
					Order(inst);
				}
			}
		}
	}

	/// The position upstream gives an operand.
	static int OperandNumber(User user, int index)
	{
		let inst = user as Instruction;
		if (inst == null)
			return index;
		switch (inst.mOpcode)
		{
		case .CleanupPad, .CatchPad: return (index == 0) ? inst.NumOperands : index;
		// A conditional branch keeps the condition, the false and the true destination in that order.
		case .Br: return ((inst.NumOperands == 3) && (index != 0)) ? 3 - index : index;
		default: return index;
		}
	}

	void PredictValue(Value original, IRFunction func)
	{
		let value = mEnumerator.Lower(original);
		if (!value.TracksUses)
			return;
		let id = GetId(value);
		if ((id == 0) || mOrder[value].mIsDone)
			return;
		mOrder[value].mIsDone = true;
		if (value.HasUses && (value.mUseList.mNext != null))
			PredictUses(value, func, id);
		if ((value is Constant) && (((Constant)value).NumOperands > 0))
		{
			VisitOperands((Constant)value, scope (operand) =>
				{
					if (operand is Constant)
						PredictValue(operand, func);
				});
		}
	}

	void PredictUses(Value value, IRFunction func, int id)
	{
		let list = scope List<(int mUser, int mOperand, int mIndex)>();
		let uses = scope List<Use*>();
		value.GetOrderedUses(uses);
		for (let use in uses)
		{
			let user = GetId(use.mUser);
			if (user != 0)
				list.Add((user, OperandNumber(use.mUser, use.OperandIndex), list.Count));
		}
		if (list.Count < 2)
			return;
		let isGlobal = id <= mLastGlobalId;
		// Users read before the value come in reading order, since their forward references are resolved one by one; later ones
		// are pushed to the front of the list.
		list.Sort(scope (a, b) =>
			{
				if (a.mUser != b.mUser)
				{
					let isBefore = !isGlobal && (Math.Max(a.mUser, b.mUser) <= id);
					return isBefore ? a.mUser <=> b.mUser : b.mUser <=> a.mUser;
				}
				return ((a.mUser <= id) && !isGlobal) ? a.mOperand <=> b.mOperand : b.mOperand <=> a.mOperand;
			});
		bool isSorted = true;
		for (int i = 1; i < list.Count; i++)
			isSorted &= list[i - 1].mIndex < list[i].mIndex;
		if (isSorted)
			return;
		let shuffle = new List<uint32>();
		for (let entry in list)
			shuffle.Add((uint32)entry.mIndex);
		mEnumerator.mUseListOrders.Add(.() { mValue = value, mFunc = func, mShuffle = shuffle });
	}

	void Predict(Module module)
	{
		let operands = scope List<Value>();
		// Constants belong to the last function that uses them, so go backward.
		for (int index = module.mFunctions.Count - 1; index >= 0; index--)
		{
			let func = module.mFunctions[index];
			if (func.IsDeclaration)
				continue;
			delegate void(Value) predict = scope:: (value) => PredictValue(value, func);
			for (let block in func.Blocks)
				PredictValue(block, func);
			for (let arg in func.mArgs)
				PredictValue(arg, func);
			for (let block in func.Blocks)
			{
				for (let inst in block.Instructions)
				{
					VisitDebugRecords(inst, predict);
					operands.Clear();
					mEnumerator.GetOperands(inst, operands);
					for (let operand in operands)
					{
						if ((operand is Constant) || (operand is InlineAsm))
							PredictValue(operand, func);
						else if (let metadata = operand as MetadataAsValue)
							VisitMetadata(metadata.mMetadata, predict);
					}
					if (let shuffle = inst as ShuffleVectorInst)
						PredictValue(mEnumerator.GetMask(shuffle.mType, shuffle.mMask), func);
					PredictValue(inst, func);
				}
			}
		}
		// The module's own orders are read before the functions, so they go last.
		for (let global in module.mGlobals)
			PredictValue(global, null);
		for (let func in module.mFunctions)
			PredictValue(func, null);
		for (let alias in module.mAliases)
			PredictValue(alias, null);
		for (let ifunc in module.mIFuncs)
			PredictValue(ifunc, null);
		for (let global in module.mGlobals)
		{
			if (global.Initializer != null)
				PredictValue(global.Initializer, null);
		}
		for (let alias in module.mAliases)
			PredictValue(alias.Target, null);
		for (let ifunc in module.mIFuncs)
			PredictValue(ifunc.Target, null);
		let data = scope List<Constant>();
		for (let func in module.mFunctions)
			mEnumerator.GetFunctionData(func, data);
		for (let constant in data)
			PredictValue(constant, null);
	}
}
