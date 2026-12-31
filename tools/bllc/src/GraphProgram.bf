// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.Target;

namespace bllc;

/// A node of a selection graph that outlives the graph.
class GraphNode
{
	public struct Input
	{
		public EVT mType;
		public GraphNode mNode;
		/// Where the frame has its first element, or -1 for chains and glue.
		public int32 mSlot;
	}

	/// Without the variant that respects the floating-point environment.
	public int32 mOpcode;
	/// Without the chain of such a variant.
	public Input[] mInputs ~ delete _;
	public Input[] mResults ~ delete _;

	// What the kinds of nodes have beyond operands
	public APInt mConstant;
	public Register mRegister;
	/// A global address, or what a register mask points to.
	public GlobalValue mGlobal;
	public BasicBlock mSource;
	/// Constants belong to the context, not to the graph.
	public Constant mConstantValue;
	public String mSymbol ~ delete _;
	public int64 mOffset;
	public int mIndex;
	public GraphBlock mBlock;
	public CondCode mCondition;
	public EVT mMemoryVT;
	public LoadExtType mExtension;
	public int32[] mMask ~ delete _;
	public uint8* mPreserved;

	public EVT Type => mResults[0].mType;
}

class GraphBlock
{
	public int mNumber;
	public GraphBlock mNext;
	public BasicBlock mSource;
	/// In an order that they can run in.
	public List<GraphNode> mNodes = new .() ~ DeleteContainerAndItems!(_);
	public List<Phi> mPhis = new .() ~ DeleteContainerAndItems!(_);

	public class Phi
	{
		public Register mRegister;
		public List<(Register register, GraphBlock block)> mIncoming = new .() ~ delete _;
	}
}

/// All graphs that SelectionDAGBuilder makes for a function, in a form that GraphInterpreter can run.
class GraphFunction
{
	public IRFunction mSource;
	public List<GraphBlock> mBlocks = new .() ~ DeleteContainerAndItems!(_);
	public List<List<GraphBlock>> mTables = new .() ~ DeleteContainerAndItems!(_);
	public List<MachineRegisterInfo.LiveIn> mLiveIns = new .() ~ delete _;
	public Dictionary<int, StackObject> mObjects = new .() ~ delete _;
	public int32 mSlotCount;
	// For va_start
	public int32 mVarArgsIndex, mSaveAreaIndex;
	public uint32 mGPOffset, mFPOffset;

	Dictionary<MachineBasicBlock, GraphBlock> mBlockOf = new .() ~ delete _;

	public struct StackObject
	{
		public int64 mSize;
		public uint64 mAlign;
		public int64 mOffset;
		public bool mIsFixed;
	}

	public this(IRFunction source) { mSource = source; }

	GraphBlock BlockOf(MachineBasicBlock block)
	{
		if (block == null)
			return null;
		if (mBlockOf.TryAdd(block, let key, let value))
		{
			*value = new .();
			mBlocks.Add(*value);
		}
		return mBlockOf[block];
	}

	static int Lanes(EVT type)
	{
		if ((type == MVT.Other) || (type == MVT.Glue) || (type == MVT.Untyped))
			return 0;
		return type.IsVector ? type.Count : 1;
	}

	/// Adds a graph. A block may have several, one after the other.
	public void Add(SelectionDAG dag, MachineBasicBlock machineBlock)
	{
		let block = BlockOf(machineBlock);
		// They go away later if no instruction reads them, and here there are none.
		mLiveIns..Clear().AddRange(dag.mMF.mRegInfo.mLiveIns);
		let known = scope Dictionary<SDNode, GraphNode>();
		let stack = scope List<(SDNode node, int next)>();
		stack.Add((dag.Root.mNode, 0));
		while (!stack.IsEmpty)
		{
			let (node, next) = stack.Back;
			if (next < node.NumOperands)
			{
				stack.Back.next++;
				if (!known.ContainsKey(node[next].mNode))
					stack.Add((node[next].mNode, 0));
				continue;
			}
			stack.PopBack();
			if (known.ContainsKey(node))
				continue;
			let copy = Copy(node, known);
			known[node] = copy;
			block.mNodes.Add(copy);
		}
	}

	GraphNode Copy(SDNode node, Dictionary<SDNode, GraphNode> known)
	{
		let result = new GraphNode();
		result.mOpcode = node.mOpcode;
		int first = 0;
		if ((node.mOpcode > 0) && (node.mOpcode < ISD.BUILTIN_OP_END) && (ISD.GetNonStrictOpcode(node.mOpcode) != null))
		{
			result.mOpcode = ISD.GetNonStrictOpcode(node.mOpcode).Value;
			first = 1;
		}
		else if ((node.mOpcode == ISD.STRICT_FSETCC) || (node.mOpcode == ISD.STRICT_FSETCCS))
		{
			result.mOpcode = ISD.SETCC;
			first = 1;
		}
		result.mInputs = new .[node.NumOperands - first];
		for (int i < result.mInputs.Count)
		{
			let operand = node[first + i];
			result.mInputs[i] = known[operand.mNode].mResults[operand.mResNo];
		}
		result.mResults = new .[node.NumValues];
		for (int i < node.NumValues)
		{
			let type = node.GetType(i);
			result.mResults[i] =
				.() { mType = type, mNode = result, mSlot = (Lanes(type) > 0) ? mSlotCount : -1 };
			mSlotCount += (.)Lanes(type);
		}

		if (let constant = node as ConstantSDNode)
			result.mConstant = constant.APIntValue;
		else if (let float = node as ConstantFPSDNode)
			result.mConstant = float.mValue.mValue.mBits;
		else if (let register = node as RegisterSDNode)
			result.mRegister = register.mRegister;
		else if (let mask = node as RegisterMaskSDNode)
			result.mPreserved = mask.mMask;
		else if (let address = node as GlobalAddressSDNode)
		{
			result.mGlobal = address.mGlobal;
			result.mOffset = address.mOffset;
		}
		else if (let symbol = node as ExternalSymbolSDNode)
			result.mSymbol = new .(symbol.mSymbol);
		else if (let slot = node as FrameIndexSDNode)
			result.mIndex = slot.mIndex;
		else if (let table = node as JumpTableSDNode)
			result.mIndex = table.mIndex;
		else if (let pool = node as ConstantPoolSDNode)
		{
			result.mConstantValue = pool.mValue;
			result.mOffset = pool.mOffset;
		}
		else if (let address = node as BlockAddressSDNode)
			result.mSource = address.mAddress.Block;
		else if (let block = node as BasicBlockSDNode)
			result.mBlock = BlockOf(block.mBlock);
		else if (let condition = node as CondCodeSDNode)
			result.mCondition = condition.mCondition;
		else if (let type = node as VTSDNode)
			result.mMemoryVT = type.mVT;
		else if (let shuffle = node as ShuffleVectorSDNode)
		{
			result.mMask = new .[node.GetType(0).Count];
			for (int i < result.mMask.Count)
				result.mMask[i] = shuffle.Mask[i];
		}
		else if (let memory = node as MemSDNode)
		{
			result.mMemoryVT = memory.mMemoryVT;
			if (let load = node as LoadSDNode)
				result.mExtension = load.ExtensionType;
			else if (let masked = node as MaskedLoadSDNode)
				result.mExtension = masked.ExtensionType;
			else if (let gather = node as MaskedGatherSDNode)
				result.mExtension = gather.ExtensionType;
			else if (node.mOpcode == ISD.ATOMIC_LOAD)
				result.mExtension = ((AtomicSDNode)node).ExtensionType;
		}
		return result;
	}

	/// Takes what is known after all graphs were made.
	public void Finish(MachineFunction func)
	{
		for (var machineBlock = func.FirstBlock; machineBlock != null; machineBlock = machineBlock.mNext)
		{
			let block = BlockOf(machineBlock);
			block.mNumber = machineBlock.mNumber;
			block.mNext = BlockOf(machineBlock.mNext);
			block.mSource = machineBlock.mSource;
			for (let inst in machineBlock.Instructions)
			{
				if (inst.Opcode != TargetOpcode.PHI)
					continue;
				let phi = new GraphBlock.Phi();
				phi.mRegister = inst[0].Reg;
				for (int i = 1; i < inst.NumOperands; i += 2)
					phi.mIncoming.Add((inst[i].Reg, BlockOf(inst[i + 1].Block)));
				block.mPhis.Add(phi);
			}
		}
		if (func.mJumpTables != null)
		{
			for (let table in func.mJumpTables.mTables)
			{
				let blocks = new List<GraphBlock>();
				for (let target in table)
					blocks.Add(BlockOf(target));
				mTables.Add(blocks);
			}
		}
		let frame = func.mFrame;
		for (int index = frame.IndexBegin; index < frame.IndexEnd; index++)
		{
			let object = frame[index];
			mObjects[index] = .() { mSize = object.mSize, mAlign = object.mAlign, mOffset = object.mOffset, mIsFixed = index < 0 };
		}
		let info = (X86MachineFunctionInfo)func.mInfo;
		mVarArgsIndex = info.mVarArgsFrameIndex;
		mSaveAreaIndex = info.mRegSaveFrameIndex;
		mGPOffset = info.mVarArgsGPOffset;
		mFPOffset = info.mVarArgsFPOffset;
	}
}
