// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAG.cpp (debug values)
using System;
using System.Collections;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

extension SelectionDAG
{
	public SDDbgInfo mDbgInfo = new .() ~ delete _;
	List<CallSiteInfo> mCallSites = new .() ~ DeleteContainerAndItems!(_);

	/// Belongs to the graph.
	public CallSiteInfo CreateCallSiteInfo()
	{
		let info = new CallSiteInfo();
		mCallSites.Add(info);
		return info;
	}

	public void AddDbgValue(SDDbgValue value, bool isParameter = false) => mDbgInfo.Add(value, isParameter);

	/// One about a single location.
	public SDDbgValue AddDbgValue(MDNode variable, MDNode expression, SDDbgOperand location, bool isIndirect, MDNode debugLoc, int32 order, bool isParameter = false)
	{
		let value = new SDDbgValue(variable, expression, debugLoc, order);
		value.mLocations.Add(location);
		value.mIsIndirect = isIndirect;
		AddDbgValue(value, isParameter);
		return value;
	}

	/// Lets debug values that refer to one value refer to another, or to a part of it if size is not 0.
	public void TransferDbgValues(SDValue from, SDValue to, int offsetInBits = 0, int sizeInBits = 0, bool invalidate = true)
	{
		if ((from.mNode === to.mNode) || !from.mNode.HasDebugValue)
			return;
		let clones = scope List<SDDbgValue>();
		for (let value in mDbgInfo.ValuesOf(from.mNode))
		{
			if (value.mIsInvalidated)
				continue;
			bool changed = false;
			let locations = scope List<SDDbgOperand>(value.mLocations);
			for (var location in ref locations)
			{
				if (location.IsValue(from))
				{
					location = SDDbgOperand(to);
					changed = true;
				}
			}
			if (!changed)
				continue;
			var expression = value.mExpression;
			// If a fragment is requested, update the expression.
			if (sizeInBits != 0)
			{
				// When splitting a larger (e.g., sign-extended) value whose lower bits are described with an SDDbgValue, do not attempt to transfer the
				// SDDbgValue to the upper bits.
				let fragment = DIExpr.GetFragment(expression);
				if (fragment.HasValue && ((uint64)(offsetInBits + sizeInBits) > fragment.Value.mSize))
					continue;
				expression = DIExpr.CreateFragment(expression, (uint64)offsetInBits, (uint64)sizeInBits);
				if (expression == null)
					continue;
			}
			clones.Add(new SDDbgValue(value, expression, locations, Math.Max(to.mNode.mIROrder, value.mOrder), value.mIsVariadic));
			if (invalidate)
			{
				value.mIsInvalidated = true;
				value.mIsEmitted = true;
			}
		}
		for (let clone in clones)
			AddDbgValue(clone);
	}

	static SDDbgOperand GetLocationOperand(SDValue value)
	{
		if (let address = value.mNode as FrameIndexSDNode)
			return .FromFrameIndex(address.mIndex);
		return SDDbgOperand(value);
	}

	/// Expresses the debug values of a node that goes away by its operands.
	public void SalvageDebugInfo(SDNode node)
	{
		if (!node.HasDebugValue || ((node.mOpcode != ISD.ADD) && (node.mOpcode != ISD.TRUNCATE)))
			return;
		let clones = scope List<SDDbgValue>();
		for (let value in mDbgInfo.ValuesOf(node))
		{
			if (value.mIsInvalidated)
				continue;
			let first = node[0];
			var expression = value.mExpression;
			let locations = scope List<SDDbgOperand>(value.mLocations);
			let count = locations.Count;
			let ops = scope List<uint64>();
			if (node.mOpcode == ISD.ADD)
			{
				let second = node[1];
				if (first.mNode is ConstantSDNode)
					continue;
				let isConstant = second.mNode is ConstantSDNode;
				// We are not allowed to turn indirect debug values variadic, so don't salvage those.
				if (!isConstant && value.mIsIndirect)
					continue;
				// Rewrite an ADD constant node into a DIExpression. Since we are performing arithmetic to compute the variable's *value* in the
				// DIExpression, we need to mark the expression with a DW_OP_stack_value.
				for (int i < count)
				{
					if (!locations[i].IsNode(node))
						continue;
					locations[i] = GetLocationOperand(first);
					ops.Clear();
					if (isConstant)
						DIExpr.AppendOffset(ops, (int64)node.GetConstantOperand(1));
					else
					{
						expression = DIExpr.ConvertToVariadic(expression);
						ops.AddRange(scope uint64[](DIExpr.cArg, (uint64)locations.Count, DIExpr.cPlus));
						locations.Add(SDDbgOperand(second));
					}
					expression = DIExpr.AppendOpsToArg(expression, ops, (.)i, true);
				}
			}
			else
			{
				DIExpr.AppendExtOps(ops, (.)first.Type.Bits, (.)node.GetType(0).Bits, false);
				for (int i < count)
				{
					if (!locations[i].IsNode(node))
						continue;
					locations[i] = GetLocationOperand(first);
					expression = DIExpr.AppendOpsToArg(expression, ops, (.)i, false);
				}
			}
			clones.Add(new SDDbgValue(value, expression, locations, value.mOrder, value.mIsVariadic || (count != locations.Count)));
			value.mIsInvalidated = true;
			value.mIsEmitted = true;
		}
		for (let clone in clones)
			AddDbgValue(clone);
	}
}
