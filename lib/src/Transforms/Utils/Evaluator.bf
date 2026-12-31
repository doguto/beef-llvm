// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/Evaluator.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.Transforms.Utils;

/// Runs functions on constants. What they store to variables is kept until the caller applies it.
/// Not to be used any more after a failure.
class Evaluator
{
	/// A constant, or an aggregate whose elements change one by one.
	class MutableValue
	{
		Constant mConstant;
		IRType mType;
		List<MutableValue> mElements ~ DeleteContainerAndItems!(_);

		public this(Constant constant)
		{
			mConstant = constant;
			mType = constant.mType;
		}

		public Constant ToConstant()
		{
			if (mElements == null)
				return mConstant;
			let elements = scope List<Constant>();
			for (let element in mElements)
				elements.Add(element.ToConstant());
			return ConstantAggregate.Get(mType, params elements);
		}

		/// The element at an offset that holds all of the type, or null.
		MutableValue FindElement(IRType type, ref APInt offset, DataLayout layout)
		{
			var inner = mType;
			let index = layout.GetGEPIndexForOffset(ref inner, ref offset);
			if (!index.HasValue || (index.Value.LimitedValue() >= (uint64)mElements.Count) || (layout.StoreSize(type) > layout.StoreSize(mType)))
				return null;
			return mElements[(int)index.Value.LimitedValue()];
		}

		public Constant Read(IRType type, APInt offset, DataLayout layout)
		{
			var offset;
			var value = this;
			while (value.mElements != null)
			{
				value = value.FindElement(type, ref offset, layout);
				if (value == null)
					return null;
			}
			return ConstantFolding.ConstantFoldLoadFromConst(value.mConstant, type, offset, layout);
		}

		bool MakeMutable()
		{
			int count;
			if (mType.IsStruct)
				count = mType.mContained.Count;
			else if (mType.IsArray || (mType.IsVector && !mType.IsScalableVector))
				count = (.)mType.NumElements;
			else
				return false;
			mElements = new .();
			for (int i < count)
				mElements.Add(new .(mConstant.GetAggregateElement(i)));
			mConstant = null;
			return true;
		}

		public bool Write(Constant constant, APInt offset, DataLayout layout)
		{
			var offset;
			let type = constant.mType;
			var value = this;
			while (!offset.IsZero || !Instruction.IsBitOrNoopPointerCastable(type, value.mType, layout))
			{
				if ((value.mElements == null) && !value.MakeMutable())
					return false;
				value = value.FindElement(type, ref offset, layout);
				if (value == null)
					return false;
			}
			DeleteContainerAndItems!(value.mElements);
			value.mElements = null;
			if (type.IsInteger && value.mType.IsPointer)
				value.mConstant = ConstantExpr.IntToPtr(constant, value.mType);
			else if (type.IsPointer && value.mType.IsInteger)
				value.mConstant = ConstantExpr.PtrToInt(constant, value.mType);
			else
				value.mConstant = ConstantFold.GetCast(.BitCast, constant, value.mType);
			return true;
		}
	}

	DataLayout mLayout;
	TargetLibraryInfo mLibrary;
	Module mModule;
	/// The values of the functions that are running, the innermost one last.
	List<Dictionary<Value, Constant>> mValues = new .() ~ DeleteContainerAndItems!(_);
	List<IRFunction> mCallStack = new .() ~ delete _;
	Dictionary<GlobalVariable, MutableValue> mMemory = new .() ~ DeleteDictionaryAndValues!(_);
	/// Stand for stack slots.
	List<GlobalVariable> mAllocas = new .() ~ delete _;
	/// Constants that are known to be fine in initializers.
	HashSet<Constant> mSimpleConstants = new .() ~ delete _;
	/// Variables that nothing changes after the function has run.
	public HashSet<GlobalVariable> mInvariants = new .() ~ delete _;

	public this(Module module, TargetLibraryInfo library)
	{
		mModule = module;
		mLayout = module.mDataLayout;
		mLibrary = library;
		mValues.Add(new .());
	}

	public ~this()
	{
		for (let alloca in mAllocas)
		{
			// Addresses that got out of the function are as good as any.
			alloca.RemoveDeadConstantUsers();
			if (alloca.HasUses)
				alloca.ReplaceAllUsesWith(Constant.NullValue(alloca.mType));
			alloca.DropAllReferences();
			if (alloca.mHasMetadata)
				alloca.Context.ReplaceValueMetadata(alloca, null);
			delete alloca;
		}
	}

	public void GetInitializers(Dictionary<GlobalVariable, Constant> initializers)
	{
		for (let pair in mMemory)
			initializers[pair.key] = pair.value.ToConstant();
	}

	Constant Get(Value value) => (value as Constant) ?? mValues.Back[value];
	void Set(Value value, Constant constant) => mValues.Back[value] = constant;

	/// The code generator can put the constant into an initializer.
	bool IsSimpleEnoughToCommit(Constant constant)
	{
		if (!mSimpleConstants.Add(constant))
			return true;
		if (let global = constant as GlobalValue)
			return (global.mDLLStorage != .Import) && !global.IsThreadLocal;
		if ((constant.NumOperands == 0) || (constant is BlockAddress))
			return true;
		if ((constant is ConstantAggregate) || (constant is ConstantSplat))
		{
			for (int i < constant.NumOperands)
			{
				if (!IsSimpleEnoughToCommit(constant.GetOperand(i)))
					return false;
			}
			return true;
		}
		let expr = constant as ConstantExpr;
		if (expr == null)
			return false;
		let first = constant.GetOperand(0);
		switch (expr.mOpcode)
		{
		case .BitCast:
		case .IntToPtr, .PtrToInt:
			if (mLayout.SizeInBits(expr.mType) != mLayout.SizeInBits(first.mType))
				return false;
		case .GetElementPtr:
			for (int i = 1; i < constant.NumOperands; i++)
			{
				if (!(constant.GetOperand(i) is ConstantInt))
					return false;
			}
		case .Add:
			if (!(constant.GetOperand(1) is ConstantInt))
				return false;
		default: return false;
		}
		return IsSimpleEnoughToCommit(first);
	}

	/// Splits a pointer into a base and an offset.
	Constant StripOffsets(Constant pointer, out APInt offset)
	{
		offset = APInt(mLayout.IndexBits(pointer.mType.AddressSpace), 0);
		let result = (Constant)pointer.StripAndAccumulateConstantOffsets(mLayout, ref offset, true);
		offset = offset.SExtOrTrunc(mLayout.IndexBits(result.mType.AddressSpace));
		return result;
	}

	Constant Load(GlobalVariable global, IRType type, APInt offset)
	{
		if (mMemory.TryGetValue(global, let value))
			return value.Read(type, offset, mLayout);
		return global.HasDefinitiveInitializer ? ConstantFolding.ConstantFoldLoadFromConst(global.Initializer, type, offset, mLayout) : null;
	}

	bool RunStore(Instruction inst)
	{
		if (inst.IsVolatile)
			return false;
		let pointer = StripOffsets(ConstantFolding.ConstantFoldConstant(Get(inst.GetOperand(1)), mLayout, mLibrary), let offset);
		let global = pointer as GlobalVariable;
		if ((global == null) || !global.HasUniqueInitializer)
			return false;
		let value = Get(inst.GetOperand(0));
		if (!IsSimpleEnoughToCommit(value))
			return false;
		if (mMemory.TryAdd(global, ?, var contents))
			*contents = new .(global.Initializer);
		return (*contents).Write(value, offset, mLayout);
	}

	/// Fine if it writes what is there already.
	bool RunMemSet(CallBase call)
	{
		if (call.IsVolatileMemIntrinsic)
			return false;
		let length = Get(call.GetOperand(2)) as ConstantInt;
		if (length == null)
			return false;
		var pointer = Get(call.GetOperand(0));
		var offset = APInt(mLayout.IndexBits(pointer.mType.AddressSpace), 0);
		let global = pointer.StripAndAccumulateConstantOffsets(mLayout, ref offset, true) as GlobalVariable;
		if (global == null)
			return false;
		let value = Get(call.GetOperand(1));
		if (value.IsNullValue && !mMemory.ContainsKey(global) && global.HasDefinitiveInitializer && global.Initializer.IsNullValue)
			return true;
		if (length.mValue.LimitedValue() > 64 * 1024)
			return false;
		for (uint64 i < length.ZExtValue)
		{
			if (Load(global, value.mType, offset) != value)
				return false;
			offset = offset + APInt(offset.Width, 1);
		}
		return true;
	}

	/// Handles intrinsics that the program does not see. Sets the result for those that return a pointer unchanged.
	bool RunIntrinsic(CallBase call, ref Constant result, ref bool isStripped, out bool isDone)
	{
		isDone = true;
		if (call.IsMemSet)
			return RunMemSet(call);
		switch (call.IntrinsicID)
		{
		case .LifetimeStart, .LifetimeEnd, .Assume, .Sideeffect, .Pseudoprobe: return true;
		case .InvariantStart:
			if (call.HasUses)
				return false;
			let size = (ConstantInt)call.GetOperand(0);
			if (let global = Get(call.GetOperand(1)).StripPointerCasts() as GlobalVariable)
			{
				if (!size.mValue.IsAllOnes && (size.mValue.LimitedValue() >= mLayout.StoreSize(global.mValueType)))
					mInvariants.Add(global);
			}
			return true;
		default:
			isDone = false;
			let stripped = call.StripPointerCastsForAliasAnalysis();
			if (stripped == call)
				return false;
			isStripped = true;
			result = ConstantFold.GetCast(.BitCast, Get(stripped), call.mType);
			return true;
		}
	}

	static IRFunction GetFunction(Constant constant)
	{
		if (let indirect = constant as GlobalIndirect)
			return indirect.mIsIFunc ? null : indirect.Target as IRFunction;
		return constant as IRFunction;
	}

	bool RunCall(CallBase call, out Constant result)
	{
		result = null;
		let callee = call.Callee.StripPointerCasts();
		let func = GetFunction(Get(callee));
		if ((func == null) || (func.FunctionType != call.mFunctionType))
			return false;
		let args = scope List<Constant>();
		for (int i < call.mNumArgs)
			args.Add(Get(call.GetOperand(i)));
		if (func.IsInterposable)
			return false;
		if (func.IsDeclaration)
		{
			result = ConstantFolding.ConstantFoldCall(call, func, args, mLibrary);
			return result != null;
		}
		if (func.IsVarArg)
			return false;
		mValues.Add(new .());
		if (!Run(func, args, out result))
			return false;
		delete mValues.PopBack();
		return true;
	}

	bool RunTerminator(Instruction inst, ref BasicBlock next)
	{
		switch (inst.mOpcode)
		{
		case .Br:
			if (!inst.IsConditional)
			{
				next = inst.GetSuccessor(0);
				return true;
			}
			let condition = Get(inst.GetOperand(0)) as ConstantInt;
			if (condition == null)
				return false;
			next = inst.GetSuccessor(condition.mValue.IsZero ? 1 : 0);
			return true;
		case .Switch:
			let value = Get(inst.GetOperand(0)) as ConstantInt;
			if (value == null)
				return false;
			next = inst.SwitchDefault;
			for (int i < inst.NumCases)
			{
				if (inst.GetCaseValue(i) == value)
					next = inst.GetCaseBlock(i);
			}
			return true;
		case .IndirectBr:
			let address = Get(inst.GetOperand(0)).StripPointerCasts() as BlockAddress;
			if (address == null)
				return false;
			next = address.Block;
			return true;
		case .Ret: return true;
		default: return false;
		}
	}

	/// Runs to the end of the block. Next is null after a return.
	bool RunBlock(Instruction start, ref BasicBlock next, ref bool isStripped)
	{
		for (var inst = start; ; inst = inst.mNext)
		{
			Constant result = null;
			let call = inst as CallBase;
			if (inst.mOpcode == .Store)
			{
				if (!RunStore(inst))
					return false;
			}
			else if (inst.mOpcode == .Load)
			{
				if (inst.IsVolatile)
					return false;
				let pointer = StripOffsets(ConstantFolding.ConstantFoldConstant(Get(inst.GetOperand(0)), mLayout, mLibrary), let offset);
				if (let global = pointer as GlobalVariable)
					result = Load(global, inst.mType, offset);
				if (result == null)
					return false;
			}
			else if (let alloca = inst as AllocaInst)
			{
				if (alloca.IsArrayAllocation)
					return false;
				let slot = new GlobalVariable(alloca.mType, alloca.mAllocatedType, false);
				slot.mModule = mModule;
				slot.mLinkage = .Internal;
				slot.Initializer = mModule.mContext.GetUndef(alloca.mAllocatedType);
				mAllocas.Add(slot);
				result = slot;
			}
			else if ((inst.mOpcode == .Call) || (inst.mOpcode == .Invoke))
			{
				if (call.Callee is InlineAsm)
					return false;
				bool isDone = false;
				if ((call.CalledFunction != null) && call.CalledFunction.IsIntrinsic && !RunIntrinsic(call, ref result, ref isStripped, out isDone))
					return false;
				if (isDone)
					continue;
				if ((result == null) && !RunCall(call, out result))
					return false;
			}
			else if (inst.IsTerminator)
				return RunTerminator(inst, ref next);
			else
			{
				let operands = scope List<Constant>();
				for (let operand in inst.Operands)
					operands.Add(Get(operand));
				result = ConstantFolding.ConstantFoldInstOperands(inst, operands, mLayout, mLibrary);
				if (result == null)
					return false;
			}
			if (inst.HasUses)
				Set(inst, ConstantFolding.ConstantFoldConstant(result, mLayout, mLibrary));
			if (inst.mOpcode == .Invoke)
			{
				next = call.NormalDest;
				return true;
			}
		}
	}

	/// Returns false if the function does something that cannot be done at compile time. Loops are not run.
	public bool Run(IRFunction func, Span<Constant> args, out Constant result)
	{
		result = null;
		if (mCallStack.Contains(func))
			return false;
		mCallStack.Add(func);
		for (let argument in func.mArgs)
			Set(argument, args[argument.mIndex]);
		let executed = scope HashSet<BasicBlock>();
		var block = func.mFirst;
		var inst = block.mFirst;
		while (true)
		{
			BasicBlock next = null;
			bool isStripped = false;
			if (!RunBlock(inst, ref next, ref isStripped))
				return false;
			if (next == null)
			{
				let end = block.Terminator;
				if (end.NumOperands > 0)
				{
					// Pointers may differ in what they promise about the memory.
					if (isStripped)
						return false;
					result = Get(end.GetOperand(0));
				}
				mCallStack.PopBack();
				return true;
			}
			if (!executed.Add(next))
				return false;
			inst = next.mFirst;
			for (; inst is PHINode; inst = inst.mNext)
				Set(inst, Get(((PHINode)inst).GetValueFor(block)));
			block = next;
		}
	}
}
