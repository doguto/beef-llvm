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

	/// Suffixes that make names unique start from 1 again.
	public void ResetSuffix() { mSuffix = 0; }

	/// The name goes to another value, which has none.
	public void Rebind(Value from, Value to)
	{
		if (from.mName == null)
			return;
		Swap!(from.mName, to.mName);
		mValues[to.mName] = to;
	}

	/// Others can get the name while the value is not in the function. It is made unique when the value comes back.
	public void Release(Value value)
	{
		if ((value.mName != null) && (Lookup(value.mName) == value))
			mValues.Remove(value.mName);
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
	/// In order of creation within the function; stays the same when the block moves.
	public int mNumber = -1;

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

	/// Debug records behind the last instruction, while the block has no terminator.
	List<DbgRecord> mTrailingRecords ~ DeleteContainerAndItems!(_);

	/// Inserts in front of next, or at the end when next is null. Debug records in front of next stay in front of the
	/// new instruction, unless atHead is set.
	public void Insert(Instruction inst, Instruction next = null, bool atHead = false)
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

		let records = (next != null) ? next.mDbgRecords : mTrailingRecords;
		if ((records != null) && ((next == null) || (!atHead && (inst.mOpcode != .PHI))))
			inst.AbsorbDbgRecords(records, false);

		// A name given before is made unique now.
		if ((mFunc != null) && (inst.mName != null) && (mFunc.mSymbols.Lookup(inst.mName) != inst))
		{
			let name = scope String(inst.mName);
			mFunc.mSymbols.SetName(inst, name);
		}
	}

	/// Debug records of the instruction move to the one behind it.
	public void Unlink(Instruction inst)
	{
		Debug.Assert(inst.mParent == this);
		if (inst.HasDbgRecords)
		{
			if (inst.mNext != null)
				inst.mNext.AbsorbDbgRecords(inst.mDbgRecords, true);
			else
			{
				if (mTrailingRecords == null)
					mTrailingRecords = new .();
				mTrailingRecords.Insert(0, inst.mDbgRecords);
				inst.mDbgRecords.Clear();
			}
		}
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

	/// Puts debug records behind the terminator in front of it.
	public void FlushTrailingRecords()
	{
		if (mTrailingRecords != null)
			mLast.AbsorbDbgRecords(mTrailingRecords, false);
	}

	/// Moves start and everything behind it to the end of target, with debug records.
	public void MoveTail(Instruction start, BasicBlock target)
	{
		start.AbsorbDbgRecords(target.mTrailingRecords, true);
		let last = mLast;
		mLast = start.mPrev;
		if (mLast != null)
			mLast.mNext = null;
		else
			mFirst = null;
		start.mPrev = target.mLast;
		if (target.mLast != null)
			target.mLast.mNext = start;
		else
			target.mFirst = start;
		target.mLast = last;
		for (var inst = start; inst != null; inst = inst.mNext)
			inst.mParent = target;
		target.mOrderValid = false;
		Swap!(mTrailingRecords, target.mTrailingRecords);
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

	/// The first instruction behind phi nodes and exception pads, or null if there is no such place. Upstream inserts
	/// here in front of attached debug records.
	public Instruction FirstInsertionPoint
	{
		get
		{
			let inst = FirstNonPhi;
			return ((inst != null) && inst.IsEHPad) ? inst.mNext : inst;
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

	public int GetNumber(out int end)
	{
		end = mFunc.mNextBlockNumber;
		return mNumber;
	}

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
			BasicBlock found = null;
			for (let use in Uses)
			{
				let inst = use.mUser as Instruction;
				if ((inst == null) || !inst.IsTerminator || (inst.mParent == null))
					continue;
				if (found != null)
					return null;
				found = inst.mParent;
			}
			return found;
		}
	}

	/// The only block with edges into this one, however many, or null.
	public BasicBlock UniquePredecessor
	{
		get
		{
			BasicBlock found = null;
			for (let pred in GetPredecessors(.. scope .()))
			{
				if ((found != null) && (found != pred))
					return null;
				found = pred;
			}
			return found;
		}
	}

	/// The only block that edges from this one lead to, or null.
	public BasicBlock UniqueSuccessor
	{
		get
		{
			BasicBlock found = null;
			for (let successor in GetSuccessors(.. scope .()))
			{
				if ((found != null) && (found != successor))
					return null;
				found = successor;
			}
			return found;
		}
	}

	public LandingPadInst LandingPad => FirstNonPhi as LandingPadInst;

	/// Drops the phi entries for one edge from pred. Phi nodes left without choice are replaced if foldPhis is set.
	public void RemovePredecessor(BasicBlock pred, bool foldPhis = false)
	{
		Instruction next;
		for (var inst = mFirst; (inst != null) && (inst.mOpcode == .PHI); inst = next)
		{
			next = inst.mNext;
			let phi = (PHINode)inst;
			defer
			{
				if (foldPhis)
					phi.FoldIfConstant();
			}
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
		if (mIsWatched)
			Context.NotifyWatchers(this);
		for (var inst = mFirst; inst != null; inst = inst.mNext)
		{
			inst.DropAllReferences();
			inst.DropDbgRecords();
		}
		if (mTrailingRecords != null)
		{
			for (let record in mTrailingRecords)
				record.Untrack();
		}
		while (mFirst != null)
			mFirst.EraseFromParent();
		if (mHasMetadata)
			Context.ReplaceValueMetadata(this, null);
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
	/// One more than the highest block number so far.
	public int mNextBlockNumber;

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
	/// Even with such a body, calls marked builtin are assumed to do what the library function does.
	public override bool IsNoBuiltinDefinition => (mFirst != null) && mAttributes.HasFn(.NoBuiltin);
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
		if (block.mNumber < 0)
			block.mNumber = mNextBlockNumber++;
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
