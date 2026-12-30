// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAGAddressAnalysis.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// An address taken apart into a base, an index and a constant.
struct BaseIndexOffset
{
	public SDValue mBase;
	public SDValue mIndex;
	/// Null if it is not known.
	public int64? mOffset;
	public bool mIsIndexSignExt;

	public this()
	{
		this = default;
	}

	public this(SDValue baseValue, SDValue index, int64? offset, bool isIndexSignExt)
	{
		mBase = baseValue;
		mIndex = index;
		mOffset = offset;
		mIsIndexSignExt = isIndexSignExt;
	}

	/// Whether the addresses differ by a constant. difference is what has to be added to this one to get the other.
	public bool EqualBaseIndex(Self other, SelectionDAG dag, out int64 difference)
	{
		difference = 0;
		if (mBase.IsNull || other.mBase.IsNull || !mOffset.HasValue || !other.mOffset.HasValue)
			return false;
		difference = other.mOffset.Value - mOffset.Value;
		if ((other.mIndex != mIndex) || (other.mIsIndexSignExt != mIsIndexSignExt))
			return false;
		if (other.mBase == mBase)
			return true;
		if (let a = mBase.mNode as GlobalAddressSDNode)
		{
			let b = other.mBase.mNode as GlobalAddressSDNode;
			if ((b == null) || (a.mGlobal != b.mGlobal))
				return false;
			difference += b.mOffset - a.mOffset;
			return true;
		}
		if (let a = mBase.mNode as ConstantPoolSDNode)
		{
			let b = other.mBase.mNode as ConstantPoolSDNode;
			if ((b == null) || (a.mValue != b.mValue))
				return false;
			difference += b.mOffset - a.mOffset;
			return true;
		}
		if (let a = mBase.mNode as FrameIndexSDNode)
		{
			if (let b = other.mBase.mNode as FrameIndexSDNode)
			{
				if (a.mIndex == b.mIndex)
					return true;
				// The places of these are already known.
				if (dag.mMF.IsFixedObject(a.mIndex) && dag.mMF.IsFixedObject(b.mIndex))
				{
					difference += dag.mMF.mFrameObjects[b.mIndex].mOffset - dag.mMF.mFrameObjects[a.mIndex].mOffset;
					return true;
				}
			}
		}
		return false;
	}

	/// Says whether two accesses overlap, or returns null if that is not known.
	public static bool? ComputeAliasing(SDNode first, LocationSize firstSize, SDNode second, LocationSize secondSize, SelectionDAG dag)
	{
		let a = Match(first, dag);
		if (a.mBase.IsNull)
			return null;
		let b = Match(second, dag);
		if (b.mBase.IsNull)
			return null;
		if (a.EqualBaseIndex(b, dag, let difference))
		{
			if ((difference >= 0) && firstSize.HasValue && !firstSize.IsScalable)
				return (int64)firstSize.Value > difference;
			if ((difference < 0) && secondSize.HasValue && !secondSize.IsScalable)
				return difference + (int64)secondSize.Value > 0;
			return null;
		}

		// Different objects on the stack do not overlap, except for those whose place is given.
		let firstFrame = a.mBase.mNode as FrameIndexSDNode, secondFrame = b.mBase.mNode as FrameIndexSDNode;
		if ((firstFrame != null) && (secondFrame != null))
		{
			if ((firstFrame.mIndex != secondFrame.mIndex) && (!dag.mMF.IsFixedObject(firstFrame.mIndex) || !dag.mMF.IsFixedObject(secondFrame.mIndex)))
				return false;
		}

		// 0 for an unknown kind of object.
		int KindOf(SDNode node) => (node is FrameIndexSDNode) ? 1 : ((node is GlobalAddressSDNode) ? 2 : ((node is ConstantPoolSDNode) ? 3 : 0));
		let firstKind = KindOf(a.mBase.mNode), secondKind = KindOf(b.mBase.mNode);
		if ((firstKind != 0) && (secondKind != 0))
		{
			if (firstKind != secondKind)
				return false;
			if (firstKind == 2)
			{
				let firstGlobal = ((GlobalAddressSDNode)a.mBase.mNode).mGlobal, secondGlobal = ((GlobalAddressSDNode)b.mBase.mNode).mGlobal;
				bool IsAlias(GlobalValue global) => (global is GlobalIndirect) && !((GlobalIndirect)global).mIsIFunc;
				if ((firstGlobal != secondGlobal) && !IsAlias(firstGlobal) && !IsAlias(secondGlobal))
					return false;
			}
		}
		return null;
	}

	/// Whether other lies in this access. bitOffset is where.
	public bool Contains(SelectionDAG dag, int64 bits, Self other, int64 otherBits, out int64 bitOffset)
	{
		bitOffset = 0;
		if (!EqualBaseIndex(other, dag, let offset) || (offset < 0))
			return false;
		bitOffset = 8 * offset;
		return bitOffset + otherBits <= bits;
	}

	static Self MatchLoadStore(LSBaseSDNode node, SelectionDAG dag)
	{
		var baseValue = dag.mTLI.UnwrapAddress(node.BasePtr);
		int64 offset = 0;
		if ((node.AddressingMode == .PreInc) || (node.AddressingMode == .PreDec))
		{
			let constant = node.Offset.mNode as ConstantSDNode;
			if (constant == null)
				return .();
			offset = (node.AddressingMode == .PreInc) ? constant.SExtValue : -constant.SExtValue;
		}

		// Collect the constants.
		while (true)
		{
			SDValue next = default;
			switch (baseValue.Opcode)
			{
			case ISD.OR, ISD.ADD, ISD.PTRADD:
				if (let constant = baseValue[1].mNode as ConstantSDNode)
				{
					if ((baseValue.Opcode != ISD.OR) || dag.MaskedValueIsZero(baseValue[0], constant.APIntValue))
					{
						offset += constant.SExtValue;
						next = baseValue[0];
					}
				}
			case ISD.LOAD, ISD.STORE:
				let access = (LSBaseSDNode)baseValue.mNode;
				if (access.IsIndexed && (baseValue.mResNo == ((access.mOpcode == ISD.LOAD) ? 1 : 0)))
				{
					if (let constant = access.Offset.mNode as ConstantSDNode)
					{
						let isDecrement = (access.AddressingMode == .PreDec) || (access.AddressingMode == .PostDec);
						offset += isDecrement ? -constant.SExtValue : constant.SExtValue;
						next = access.BasePtr;
					}
				}
			default:
			}
			if (next.IsNull)
				break;
			baseValue = dag.mTLI.UnwrapAddress(next);
		}

		SDValue index = default;
		bool isSignExt = false;
		if (baseValue.IsAnyAdd)
		{
			// A scaled index is a part of the base.
			if (baseValue[1].Opcode == ISD.MUL)
				return .(baseValue, index, offset, isSignExt);
			index = baseValue[1];
			let possibleBase = baseValue[0];
			if (index.Opcode == ISD.SIGN_EXTEND)
			{
				index = index[0];
				isSignExt = true;
			}
			if (!index.IsAnyAdd || !(index[1].mNode is ConstantSDNode))
				return .(possibleBase, index, offset, isSignExt);
			offset += ((ConstantSDNode)index[1].mNode).SExtValue;
			index = index[0];
			isSignExt = index.Opcode == ISD.SIGN_EXTEND;
			if (isSignExt)
				index = index[0];
			baseValue = possibleBase;
		}
		return .(baseValue, index, offset, isSignExt);
	}

	/// The address that a node accesses. The base is missing if the node is of another kind.
	public static Self Match(SDNode node, SelectionDAG dag)
	{
		if (let access = node as LSBaseSDNode)
			return MatchLoadStore(access, dag);
		if (node is LifetimeSDNode)
			return .(node[1], default, 0, false);
		return .();
	}
}
