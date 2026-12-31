// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAGDumper.cpp
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// Writes graphs as text.
class SelectionDAGDumper
{
	readonly SelectionDAG mDAG;
	readonly String mOut;

	public this(SelectionDAG dag, String output)
	{
		mDAG = dag;
		mOut = output;
	}

	/// All nodes, operands before their users where one user is all there is.
	public void Run()
	{
		mOut.AppendF($"SelectionDAG has {mDAG.NodeCount} nodes:\n");
		let root = mDAG.Root.mNode;
		for (var node = mDAG.FirstNode; node != null; node = node.mNextNode)
		{
			if (!node.HasOneUse && (node != root) && (!IsInline(node) || node.UseEmpty))
				DumpNodes(node, 2);
		}
		if (root != null)
			DumpNodes(root, 2);
	}

	/// Such nodes stand where they are used.
	static bool IsInline(SDNode node) => (node.mOpcode != ISD.EntryToken) && (node.NumOperands == 0);

	void DumpNodes(SDNode node, int indent)
	{
		for (int i < node.NumOperands)
		{
			let operand = node[i].mNode;
			if ((operand != null) && !IsInline(operand) && operand.HasOneUse)
				DumpNodes(operand, indent + 2);
		}
		mOut.Append(' ', indent);
		Node(node);
		mOut.Append('\n');
	}

	public void Node(SDNode node)
	{
		mOut.AppendF($"t{node.mPersistentID}: ");
		Types(node);
		mOut.Append(" = ");
		Name(node);
		Details(node);
		for (int i < node.NumOperands)
		{
			mOut.Append((i > 0) ? ", " : " ");
			let value = node[i];
			if (value.mNode == null)
				mOut.Append("<null>");
			else if (IsInline(value.mNode))
			{
				Name(value.mNode);
				mOut.Append(':');
				Types(value.mNode);
				Details(value.mNode);
			}
			else
			{
				mOut.AppendF($"t{value.mNode.mPersistentID}");
				if (value.mResNo != 0)
					mOut.AppendF($":{value.mResNo}");
			}
		}
	}

	void Types(SDNode node)
	{
		for (int i < node.NumValues)
		{
			if (i > 0)
				mOut.Append(',');
			if (node.GetType(i) == MVT.Other)
				mOut.Append("ch");
			else
				node.GetType(i).ToString(mOut);
		}
	}

	void Name(SDNode node)
	{
		if (node.IsMachineOpcode)
		{
			mOut.Append(mDAG.mMF.mInstrInfo.GetName(node.MachineOpcode));
			return;
		}
		let condition = node as CondCodeSDNode;
		if (condition != null)
		{
			mOut.Append(ConditionName(condition.mCondition));
			return;
		}
		if ((node.mOpcode == ISD.INTRINSIC_WO_CHAIN) || (node.mOpcode == ISD.INTRINSIC_W_CHAIN) || (node.mOpcode == ISD.INTRINSIC_VOID))
		{
			let index = (node.mOpcode == ISD.INTRINSIC_WO_CHAIN) ? 0 : 1;
			mOut.Append(Intrinsic.Get((IntrinsicID)(int)node.GetConstantOperand(index)).mName);
			return;
		}
		if (node.mOpcode == ISD.Constant || node.mOpcode == ISD.TargetConstant)
		{
			mOut.Append(node.HasBit(SDNode.cOpaqueBit) ? "Opaque" : "", (node.mOpcode == ISD.Constant) ? "Constant" : "TargetConstant");
			return;
		}
		var name = (node.mOpcode < ISD.BUILTIN_OP_END) ? ISD.GetName(node.mOpcode) : mDAG.mTSI.GetTargetNodeName(node.mOpcode);
		if (name.IsEmpty)
			mOut.AppendF($"<<Unknown Node #{node.mOpcode}>>");
		else
			mOut.Append(name);
	}

	static StringView ConditionName(CondCode condition)
	{
		switch (condition)
		{
		case .SETOEQ: return "setoeq";
		case .SETOGT: return "setogt";
		case .SETOGE: return "setoge";
		case .SETOLT: return "setolt";
		case .SETOLE: return "setole";
		case .SETONE: return "setone";
		case .SETO: return "seto";
		case .SETUO: return "setuo";
		case .SETUEQ: return "setueq";
		case .SETUGT: return "setugt";
		case .SETUGE: return "setuge";
		case .SETULT: return "setult";
		case .SETULE: return "setule";
		case .SETUNE: return "setune";
		case .SETEQ: return "seteq";
		case .SETGT: return "setgt";
		case .SETGE: return "setge";
		case .SETLT: return "setlt";
		case .SETLE: return "setle";
		case .SETNE: return "setne";
		case .SETTRUE: return "settrue";
		case .SETTRUE2: return "settrue2";
		case .SETFALSE: return "setfalse";
		case .SETFALSE2: return "setfalse2";
		case .SETCC_INVALID: return "setcc_invalid";
		}
	}

	void Flag(SDNode node, SDNodeFlags flag, StringView name)
	{
		if (node.mFlags.Has(flag))
			mOut.Append(" ", name);
	}

	void Offset(int64 offset, uint32 flags)
	{
		if (offset > 0)
			mOut.AppendF($" + {offset}");
		else
			mOut.AppendF($" {offset}");
		if (flags != 0)
			mOut.AppendF($" [TF={flags}]");
	}

	void Details(SDNode node)
	{
		Flag(node, .NoUnsignedWrap, "nuw");
		Flag(node, .NoSignedWrap, "nsw");
		Flag(node, .Exact, "exact");
		Flag(node, .Disjoint, "disjoint");
		Flag(node, .SameSign, "samesign");
		Flag(node, .InBounds, "inbounds");
		Flag(node, .NonNeg, "nneg");
		Flag(node, .NoNaNs, "nnan");
		Flag(node, .NoInfs, "ninf");
		Flag(node, .NoSignedZeros, "nsz");
		Flag(node, .AllowReciprocal, "arcp");
		Flag(node, .AllowContract, "contract");
		Flag(node, .ApproximateFuncs, "afn");
		Flag(node, .AllowReassociation, "reassoc");
		Flag(node, .NoFPExcept, "nofpexcept");

		if (let shuffle = node as ShuffleVectorSDNode)
		{
			mOut.Append('<');
			for (int i < node.GetType(0).Count)
			{
				let index = shuffle.Mask[i];
				if (i > 0)
					mOut.Append(',');
				if (index < 0)
					mOut.Append('u');
				else
					index.ToString(mOut);
			}
			mOut.Append('>');
		}
		else if (let constant = node as ConstantSDNode)
		{
			mOut.Append('<');
			constant.APIntValue.ToString(mOut, 10, true);
			mOut.Append('>');
		}
		else if (let float = node as ConstantFPSDNode)
			mOut.AppendF($"<{float.mValue}>");
		else if (let address = node as GlobalAddressSDNode)
		{
			mOut.AppendF($"<@{address.mGlobal.mName}>");
			Offset(address.mOffset, address.mTargetFlags);
		}
		else if (let slot = node as FrameIndexSDNode)
			mOut.AppendF($"<{slot.mIndex}>");
		else if (let table = node as JumpTableSDNode)
			mOut.AppendF($"<{table.mIndex}>");
		else if (let pool = node as ConstantPoolSDNode)
		{
			mOut.AppendF($"<{pool.mValue}>");
			Offset(pool.mOffset, pool.mTargetFlags);
		}
		else if (let block = node as BasicBlockSDNode)
			mOut.AppendF($"<%bb.{block.mBlock.mNumber}>");
		else if (let register = node as RegisterSDNode)
		{
			mOut.Append(' ');
			mDAG.mMF.mRegisterInfo.PrintRegister(register.mRegister, mOut);
		}
		else if (let symbol = node as ExternalSymbolSDNode)
			mOut.AppendF($"'{symbol.mSymbol}'");
		else if (let type = node as VTSDNode)
			mOut.AppendF($":{type.mVT}");
		else if (let blockAddress = node as BlockAddressSDNode)
			Offset(blockAddress.mOffset, blockAddress.mTargetFlags);
		else if (let cast = node as AddrSpaceCastSDNode)
			mOut.AppendF($"[{cast.mSrcAddressSpace} -> {cast.mDestAddressSpace}]");
		else if (let align = node as AssertAlignSDNode)
			mOut.AppendF($"<{align.mAlign}>");
		else if (let memory = node as MemSDNode)
			Memory(memory);
	}

	void Memory(MemSDNode node)
	{
		let mmo = node.mMMO;
		mOut.AppendF("<({}{}{} align {})", ((mmo.mFlags & .Volatile) != 0) ? "volatile " : "", ((mmo.mFlags & .Load) != 0) ? "load" : "",
			((mmo.mFlags & .Store) != 0) ? "store" : "", mmo.Align);
		if (let load = node as LoadSDNode)
		{
			let kind = load.ExtensionType;
			if (kind != .NonExtLoad)
				mOut.AppendF($", {(kind == .ExtLoad) ? "anyext" : ((kind == .SExtLoad) ? "sext" : "zext")} from {node.mMemoryVT}");
		}
		else if ((node is StoreSDNode) && ((StoreSDNode)node).IsTruncatingStore)
			mOut.AppendF($", trunc to {node.mMemoryVT}");
		mOut.Append('>');
	}
}
