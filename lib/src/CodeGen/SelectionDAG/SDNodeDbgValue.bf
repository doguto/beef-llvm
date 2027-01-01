// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SDNodeDbgValue.h and of SDDbgInfo in llvm/include/llvm/CodeGen/SelectionDAG.h
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

/// A single location of a debug value while instructions are selected.
struct SDDbgOperand
{
	public enum Kind : uint8
	{
		case Node, Constant, FrameIndex, Register;
	}

	public Kind mKind;
	/// Of a node.
	public SDValue mValue;
	public Value mConstant;
	public int mFrameIndex;
	public Register mRegister;

	public this(SDValue value)
	{
		this = default;
		mKind = .Node;
		mValue = value;
	}

	public this(Value constant)
	{
		this = default;
		mKind = .Constant;
		mConstant = constant;
	}

	public static Self FromFrameIndex(int index)
	{
		Self result = default;
		result.mKind = .FrameIndex;
		result.mFrameIndex = index;
		return result;
	}

	public static Self FromRegister(Register register)
	{
		Self result = default;
		result.mKind = .Register;
		result.mRegister = register;
		return result;
	}

	public bool IsValue(SDValue value) => (mKind == .Node) && (mValue == value);
	public bool IsNode(SDNode node) => (mKind == .Node) && (mValue.mNode === node);
}

/// What a debug record becomes while instructions are selected.
class SDDbgValue
{
	public List<SDDbgOperand> mLocations = new .() ~ delete _;
	/// Nodes that it needs besides those of the locations.
	public List<SDNode> mDependencies ~ delete _;
	public MDNode mVariable;
	public MDNode mExpression;
	public MDNode mDebugLoc;
	/// The order of the node in front of it.
	public int32 mOrder;
	public bool mIsIndirect;
	public bool mIsVariadic;
	/// The node that makes the value is gone.
	public bool mIsInvalidated;
	public bool mIsEmitted;

	public this(MDNode variable, MDNode expression, MDNode debugLoc, int32 order)
	{
		mVariable = variable;
		mExpression = expression;
		mDebugLoc = debugLoc;
		mOrder = order;
	}

	/// The same about other locations.
	public this(SDDbgValue other, MDNode expression, List<SDDbgOperand> locations, int32 order, bool isVariadic) :
		this(other.mVariable, expression, other.mDebugLoc, order)
	{
		mLocations.AddRange(locations);
		if (other.mDependencies != null)
			mDependencies = new .(other.mDependencies);
		mIsIndirect = other.mIsIndirect;
		mIsVariadic = isVariadic;
	}

	public void AddDependency(SDNode node)
	{
		if (mDependencies == null)
			mDependencies = new .();
		mDependencies.Add(node);
	}

	public void GetNodes(List<SDNode> nodes)
	{
		for (let location in mLocations)
		{
			if (location.mKind == .Node)
				nodes.Add(location.mValue.mNode);
		}
		if (mDependencies != null)
			nodes.AddRange(mDependencies);
	}
}

class SDDbgLabel
{
	public MDNode mLabel;
	public MDNode mDebugLoc;
	public int32 mOrder;
}

/// The debug values of a block, and which nodes they use.
class SDDbgInfo
{
	public List<SDDbgValue> mValues = new .() ~ DeleteContainerAndItems!(_);
	public List<SDDbgValue> mByValParameters = new .() ~ DeleteContainerAndItems!(_);
	public List<SDDbgLabel> mLabels = new .() ~ DeleteContainerAndItems!(_);
	Dictionary<SDNode, List<SDDbgValue>> mByNode = new .() ~ DeleteDictionaryAndValues!(_);

	public bool IsEmpty => mValues.IsEmpty && mByValParameters.IsEmpty && mLabels.IsEmpty;

	public void Add(SDDbgValue value, bool isParameter)
	{
		(isParameter ? mByValParameters : mValues).Add(value);
		for (let node in value.GetNodes(.. scope .()))
		{
			if (node == null)
				continue;
			node.HasDebugValue = true;
			if (mByNode.TryAdd(node, ?, var list))
				*list = new .();
			(*list).Add(value);
		}
	}

	/// The values that need a node are lost with it.
	public void Erase(SDNode node)
	{
		if (!node.HasDebugValue)
			return;
		if (mByNode.GetAndRemove(node) case .Ok(let entry))
		{
			for (let value in entry.value)
				value.mIsInvalidated = true;
			delete entry.value;
		}
	}

	public void Clear()
	{
		ClearAndDeleteItems!(mValues);
		ClearAndDeleteItems!(mByValParameters);
		ClearAndDeleteItems!(mLabels);
		for (let list in mByNode.Values)
			delete list;
		mByNode.Clear();
	}

	public Span<SDDbgValue> ValuesOf(SDNode node) => mByNode.TryGetValue(node, let list) ? list : Span<SDDbgValue>();
}
