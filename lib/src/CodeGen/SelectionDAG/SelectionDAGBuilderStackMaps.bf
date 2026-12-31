// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/CodeGen/SelectionDAG/SelectionDAGBuilder.cpp: visitStackmap, visitPatchpoint
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;

namespace BeefLLVM.CodeGen;

extension SelectionDAGBuilder
{
	/// Fills in a call whose arguments are numArgs operands of an intrinsic from argIndex on.
	void PopulateCallLoweringInfo(CallLoweringInfo info, CallBase call, int argIndex, int numArgs, SDValue callee, IRType returnType, AttributeSet returnAttributes,
		bool isPatchPoint)
	{
		for (int i = argIndex; i < argIndex + numArgs; i++)
		{
			let value = call.GetOperand(i);
			var entry = ArgListEntry(GetValue(value), value.mType);
			entry.SetAttributes(call, i);
			info.mArgs.Add(entry);
		}
		info.mLoc = Loc;
		info.mChain = GetRoot();
		info.SetCallee(call.mCallingConv, returnType, callee, returnAttributes);
		info.mIsReturnValueUsed = call.HasUses;
		info.mIsPatchPoint = isPatchPoint;
		info.mIsPreallocated = call.GetOperandBundle("preallocated") != null;
	}

	/// Add a stack map intrinsic call's live variable operands to a stackmap or patchpoint target node's operand list.
	void AddStackMapLiveVars(CallBase call, int start, List<SDValue> operands)
	{
		for (int i = start; i < call.mNumArgs; i++)
		{
			let value = GetValue(call.GetOperand(i));
			// Things on the stack are pointer-typed, meaning that they are already legal and can be emitted directly to target nodes. The runtime may also assume that
			// the place of an alloca is valid at any point of the function, so it must not go to a register.
			if (let object = value.mNode as FrameIndexSDNode)
				operands.Add(mDAG.GetTargetFrameIndex(object.mIndex, value.Type));
			else
				operands.Add(value);
		}
	}

	SDValue TargetConstantArg(CallBase call, int index)
	{
		let value = GetValue(call.GetOperand(index));
		return mDAG.GetTargetConstant(value.mNode.AsZExtValue, Loc, value.Type);
	}

	/// void @llvm.experimental.stackmap(i64 <id>, i32 <numShadowBytes>, [live variables...])
	void VisitStackmap(CallBase call)
	{
		// The stackmap intrinsic only records the live variables (the arguments passed to it) and emits NOPS (if requested). Unlike the patchpoint intrinsic, this
		// won't be lowered to a function call. This means we don't have to worry about calling conventions and target specific lowering code. Instead we perform the
		// call lowering right here.
		GetValue(call.Callee);
		let loc = Loc;
		var chain = mDAG.GetCallSeqStart(GetRoot(), 0, 0, loc);
		let operands = scope List<SDValue>();
		operands.Add(chain);
		operands.Add(chain.GetValue(1));
		operands.Add(TargetConstantArg(call, StackMapOpers.cID));
		operands.Add(TargetConstantArg(call, StackMapOpers.cShadowBytes));
		AddStackMapLiveVars(call, StackMapOpers.cVariables, operands);
		chain = mDAG.GetNode(ISD.STACKMAP, loc, mDAG.GetVTList(MVT.Other, MVT.Glue), (Span<SDValue>)operands);
		// Stackmaps don't generate values, so nothing goes into the NodeMap.
		mDAG.SetRoot(mDAG.GetCallSeqEnd(chain, (uint64)0, (uint64)0, chain.GetValue(1), loc));
		MF.mFrame.mHasStackMap = true;
	}

	/// <ty> @llvm.experimental.patchpoint.<ty>(i64 <id>, i32 <numBytes>, i8* <target>, i32 <numArgs>, [Args...], [live variables...])
	void VisitPatchpoint(CallBase call, BasicBlock ehPad = null)
	{
		let isAnyReg = call.mCallingConv == CallingConv.cAnyReg;
		let hasDef = !call.mType.IsVoid;
		let loc = Loc;
		var callee = GetValue(call.GetOperand(PatchPointOpers.cTarget));
		// Handle immediate and symbolic callees.
		if (let constant = callee.mNode as ConstantSDNode)
			callee = mDAG.GetIntPtrConstant(constant.ZExtValue, loc, true);
		else if (let symbolic = callee.mNode as GlobalAddressSDNode)
			callee = mDAG.GetTargetGlobalAddress(symbolic.mGlobal, SDLoc(symbolic), symbolic.GetType(0));
		// Get the real number of arguments participating in the call <numArgs>
		let numArgs = (int)GetValue(call.GetOperand(PatchPointOpers.cArgCount)).mNode.AsZExtValue;
		// Skip the four meta args: <id>, <numNopBytes>, <target>, <numArgs>
		let numMeta = PatchPointOpers.cCallConv;
		Runtime.Assert(call.mNumArgs >= numMeta + numArgs, "Not enough arguments provided to the patchpoint intrinsic");

		// For AnyRegCC the arguments are lowered later on manually.
		let info = scope CallLoweringInfo(mDAG);
		PopulateCallLoweringInfo(info, call, numMeta, isAnyReg ? 0 : numArgs, callee, isAnyReg ? mDAG.mContext.VoidType : call.mType, call.mAttributes.mRet, true);
		let result = LowerInvokable(info, ehPad);
		var end = result.chain.mNode;
		if (end.mOpcode == ISD.EH_LABEL)
			end = end[0].mNode;
		if (hasDef && (end.mOpcode == ISD.CopyFromReg))
			end = end[0].mNode;
		// Get a call instruction from the call sequence chain. Tail calls are not allowed.
		Runtime.Assert(end.mOpcode == ISD.CALLSEQ_END, "Expected a callseq node.");
		let node = end[0].mNode;
		let hasGlue = node.GluedNode != null;
		let count = node.NumOperands;

		// Replace the target specific call node with the patchable intrinsic: chain, glue, register mask, <id>, <numBytes>, callee, <numArgs>, <cc>, ...
		let operands = scope List<SDValue>();
		operands.Add(node[0]);
		if (hasGlue)
			operands.Add(node[count - 1]);
		let maskIndex = count - (hasGlue ? 2 : 1);
		operands.Add(node[maskIndex]);
		operands.Add(mDAG.GetTargetConstant(GetValue(call.GetOperand(PatchPointOpers.cID)).mNode.AsZExtValue, loc, MVT.i64));
		operands.Add(mDAG.GetTargetConstant(GetValue(call.GetOperand(PatchPointOpers.cBytes)).mNode.AsZExtValue, loc, MVT.i32));
		operands.Add(callee);
		// Adjust <numArgs> to account for any arguments that have been passed on the stack instead. Call Node: Chain, Target, {Args}, RegMask, [Glue]
		operands.Add(mDAG.GetTargetConstant((.)(isAnyReg ? numArgs : count - (hasGlue ? 4 : 3)), loc, MVT.i32));
		operands.Add(mDAG.GetTargetConstant(call.mCallingConv, loc, MVT.i32));
		// Add the arguments we omitted previously. The register allocator should place these in any free register.
		if (isAnyReg)
		{
			for (int i = numMeta; i < numMeta + numArgs; i++)
				operands.Add(GetValue(call.GetOperand(i)));
		}
		// Push the arguments from the call instruction.
		for (int i = 2; i < maskIndex; i++)
			operands.Add(node[i]);
		// Push live variables for the stack map.
		AddStackMapLiveVars(call, numMeta + numArgs, operands);

		SDVTList types;
		if (isAnyReg && hasDef)
		{
			// Create the return types based on the intrinsic definition
			let values = scope List<EVT>();
			CodeGenAnalysis.ComputeValueVTs(TLI, Layout, call.mType, values);
			Runtime.Assert(values.Count == 1, "Expected only one return value type.");
			// There is always a chain and a glue type at the end
			types = mDAG.GetVTList(values[0], MVT.Other, MVT.Glue);
		}
		else
			types = mDAG.GetVTList(MVT.Other, MVT.Glue);
		let patchPoint = mDAG.GetNode(ISD.PATCHPOINT, loc, types, (Span<SDValue>)operands);
		if (hasDef)
			SetValue(call, isAnyReg ? patchPoint : result.result);

		// Fixup the consumers of the intrinsic. The chain and glue may be used in the call sequence. Furthermore the location of the chain and glue can change when the
		// AnyReg calling convention is used and the intrinsic returns a value.
		if (isAnyReg && hasDef)
			mDAG.ReplaceAllUsesOfValuesWith(SDValue[?](SDValue(node, 0), SDValue(node, 1)), SDValue[?](patchPoint.GetValue(1), patchPoint.GetValue(2)));
		else
			mDAG.ReplaceAllUsesWith(node, patchPoint.mNode);
		mDAG.DeleteNode(node);
		MF.mFrame.mHasPatchPoint = true;
	}
}
