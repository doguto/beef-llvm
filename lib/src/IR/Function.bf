// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/include/llvm/IR/{Argument,BasicBlock,Function,ValueSymbolTable}.h and their implementations
using System;
using System.Collections;
using System.Diagnostics;
using BeefLLVM.Support;

namespace BeefLLVM.IR;

class Argument : Value
{
	public IRFunction mFunc;
	public int mIndex;

	public this(IRType type, IRFunction func, int index) : base(type)
	{
		mFunc = func;
		mIndex = index;
	}
}

/// Names of the values inside one function, or of the globals of one module.
class SymbolTable
{
	/// Keys point into the values' own names.
	Dictionary<StringView, Value> mValues = new .() ~ delete _;
	int mSuffix;

	public Value Lookup(StringView name)
	{
		if (mValues.TryGetValue(name, let value))
			return value;
		return null;
	}

	/// All named values. In the order they were named as long as no name was removed.
	public Dictionary<StringView, Value>.ValueEnumerator Values => mValues.Values;

	/// Names a value, adding a numeric suffix when the name is taken. An empty name removes the current one.
	public void SetName(Value value, StringView name)
	{
		let wanted = scope String(name);
		Remove(value);
		if (wanted.IsEmpty)
			return;
		let unique = new String(wanted);
		while (mValues.ContainsKey(unique))
		{
			unique.Set(wanted);
			if (value is GlobalValue)
				unique.Append('.');
			(++mSuffix).ToString(unique);
		}
		value.mName = unique;
		mValues[unique] = value;
		if (let func = value as IRFunction)
			func.mIntrinsic = Intrinsic.Lookup(unique);
	}

	public void Remove(Value value)
	{
		if (value.mName == null)
			return;
		if (Lookup(value.mName) == value)
			mValues.Remove(value.mName);
		DeleteAndNullify!(value.mName);
	}
}

/// A list of instructions ending in a terminator. Its use list holds terminators, phis and block addresses.
class BasicBlock : Value, IGraphNode<BasicBlock>
{
	public IRFunction mFunc;
	public Instruction mFirst;
	public Instruction mLast;
	public BasicBlock mPrev;
	public BasicBlock mNext;

	public this(Context context) : base(context.LabelType)
	{
	}

	public ~this()
	{
		var inst = mFirst;
		while (inst != null)
		{
			let next = inst.mNext;
			delete inst;
			inst = next;
		}
	}

	public bool IsEntry => (mFunc != null) && (mFunc.mFirst == this);
	public Instruction Terminator => ((mLast != null) && mLast.IsTerminator) ? mLast : null;
	public InstEnumerator Instructions => .(mFirst);

	/// Inserts in front of next, or at the end when next is null.
	public void Insert(Instruction inst, Instruction next = null)
	{
		Debug.Assert(inst.mParent == null);
		inst.mParent = this;
		mOrderValid = false;
		inst.mNext = next;
		inst.mPrev = (next != null) ? next.mPrev : mLast;
		if (inst.mPrev != null)
			inst.mPrev.mNext = inst;
		else
			mFirst = inst;
		if (next != null)
			next.mPrev = inst;
		else
			mLast = inst;
	}

	public void Unlink(Instruction inst)
	{
		Debug.Assert(inst.mParent == this);
		if (inst.mPrev != null)
			inst.mPrev.mNext = inst.mNext;
		else
			mFirst = inst.mNext;
		if (inst.mNext != null)
			inst.mNext.mPrev = inst.mPrev;
		else
			mLast = inst.mPrev;
		inst.mParent = null;
		inst.mPrev = null;
		inst.mNext = null;
	}

	public Instruction FirstNonPhi
	{
		get
		{
			var inst = mFirst;
			while ((inst != null) && (inst.mOpcode == .PHI))
				inst = inst.mNext;
			return inst;
		}
	}

	/// Appends one entry per incoming edge, so a block with two edges here appears twice.
	public void GetPredecessors(List<BasicBlock> preds)
	{
		for (let use in Uses)
		{
			let inst = use.mUser as Instruction;
			if ((inst != null) && inst.IsTerminator && (inst.mParent != null))
				preds.Add(inst.mParent);
		}
	}

	/// Appends one entry per edge, in the order of Instruction.GetSuccessor.
	public void GetSuccessors(List<BasicBlock> successors)
	{
		let inst = Terminator;
		if (inst == null)
			return;
		let catchSwitch = inst as CatchSwitchInst;
		let unwindsFirst = (catchSwitch != null) && catchSwitch.mHasUnwindDest;
		if (unwindsFirst)
			successors.Add((BasicBlock)inst.GetOperand(inst.NumOperands - 1));
		for (int i < inst.NumOperands - (unwindsFirst ? 1 : 0))
		{
			if (let block = inst.GetOperand(i) as BasicBlock)
				successors.Add(block);
		}
	}

	/// Appends the block as an operand prints it, without its type.
	public void PrintName(String strBuffer) => AsmWriter.PrintOperand(this, strBuffer, false);

	/// Set while mOrder of the instructions is increasing.
	public bool mOrderValid;

	/// Numbers the instructions for Instruction.ComesBefore.
	public void RenumberInstructions()
	{
		int32 order = 0;
		for (var inst = mFirst; inst != null; inst = inst.mNext)
			inst.mOrder = order++;
		mOrderValid = true;
	}

	/// The only predecessor when there is exactly one edge into the block, or null.
	public BasicBlock SinglePredecessor
	{
		get
		{
			let preds = scope List<BasicBlock>();
			GetPredecessors(preds);
			return (preds.Count == 1) ? preds[0] : null;
		}
	}

	/// Drops the phi entries for one edge from pred.
	public void RemovePredecessor(BasicBlock pred)
	{
		for (var inst = mFirst; (inst != null) && (inst.mOpcode == .PHI); inst = inst.mNext)
		{
			let phi = (PHINode)inst;
			for (int i < phi.NumIncoming)
			{
				if (phi.GetIncomingBlock(i) == pred)
				{
					phi.RemoveIncoming(i);
					break;
				}
			}
		}
	}

	/// Unlinks and frees the block with its instructions. Values defined here must have no users elsewhere.
	public void EraseFromParent()
	{
		for (var inst = mFirst; inst != null; inst = inst.mNext)
			inst.DropAllReferences();
		while (mFirst != null)
			mFirst.EraseFromParent();
		mFunc.mSymbols.Remove(this);
		mFunc.Unlink(this);
		delete this;
	}
}

/// Walks a block's instructions. The current one may be erased during the walk.
struct InstEnumerator : IEnumerator<Instruction>
{
	Instruction mNext;

	public this(Instruction first)
	{
		mNext = first;
	}

	public Self GetEnumerator() => this;

	public Result<Instruction> GetNext() mut
	{
		if (mNext == null)
			return .Err;
		let current = mNext;
		mNext = current.mNext;
		return current;
	}
}

class IRFunction : GlobalObject
{
	public List<Argument> mArgs = new .() ~ DeleteContainerAndItems!(_);
	public BasicBlock mFirst;
	public BasicBlock mLast;
	public SymbolTable mSymbols = new .() ~ delete _;
	public AttributeList mAttributes = new .() ~ delete _;
	public uint32 mCallingConv;
	public String mGC ~ delete _;
	/// Kept in step with the name. Null for other functions and for unknown names in the llvm. namespace.
	public Intrinsic mIntrinsic;

	public this(IRType pointerType, IRType functionType) : base(pointerType, functionType)
	{
		for (int i < functionType.NumParams)
			mArgs.Add(new .(functionType.GetParam(i), this, i));
	}

	public ~this()
	{
		var block = mFirst;
		while (block != null)
		{
			let next = block.mNext;
			delete block;
			block = next;
		}
	}

	// Kept as operands so that they follow replaced globals.
	public Constant PrefixData { get => GetData(0); set => SetData(0, value); }
	public Constant PrologueData { get => GetData(1); set => SetData(1, value); }
	public Constant Personality { get => GetData(2); set => SetData(2, value); }

	Constant GetData(int index) => (NumOperands > 0) ? (Constant)GetOperand(index) : null;

	void SetData(int index, Constant value)
	{
		if (NumOperands == 0)
			AddOperands(scope Value[](null, null, null));
		SetOperand(index, value);
	}

	public IRType FunctionType => mValueType;
	public IRType ReturnType => mValueType.ReturnType;
	public override bool IsDeclaration => mFirst == null;
	public bool IsIntrinsic => Name.StartsWith("llvm.");
	public BlockEnumerator Blocks => .(mFirst);

	public int NumBlocks
	{
		get
		{
			int count = 0;
			for (var block = mFirst; block != null; block = block.mNext)
				count++;
			return count;
		}
	}

	/// Inserts in front of next, or at the end when next is null.
	public void Insert(BasicBlock block, BasicBlock next = null)
	{
		Debug.Assert(block.mFunc == null);
		block.mFunc = this;
		block.mNext = next;
		block.mPrev = (next != null) ? next.mPrev : mLast;
		if (block.mPrev != null)
			block.mPrev.mNext = block;
		else
			mFirst = block;
		if (next != null)
			next.mPrev = block;
		else
			mLast = block;
	}

	public void Unlink(BasicBlock block)
	{
		if (block.mPrev != null)
			block.mPrev.mNext = block.mNext;
		else
			mFirst = block.mNext;
		if (block.mNext != null)
			block.mNext.mPrev = block.mPrev;
		else
			mLast = block.mPrev;
		block.mFunc = null;
		block.mPrev = null;
		block.mNext = null;
	}

	public BasicBlock AddBlock(StringView name = "")
	{
		let block = new BasicBlock(Context);
		Insert(block);
		mSymbols.SetName(block, name);
		return block;
	}
}

/// Walks a function's blocks. The current one may be erased during the walk.
struct BlockEnumerator : IEnumerator<BasicBlock>
{
	BasicBlock mNext;

	public this(BasicBlock first)
	{
		mNext = first;
	}

	public Self GetEnumerator() => this;

	public Result<BasicBlock> GetNext() mut
	{
		if (mNext == null)
			return .Err;
		let current = mNext;
		mNext = current.mNext;
		return current;
	}
}
