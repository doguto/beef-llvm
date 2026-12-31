// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
using System;
using System.Collections;
using BeefLLVM.ADT;

namespace BeefLLVM.CodeGen;

/// Finds graphs that no part of the code generator should make. Upstream has assertions in many places instead, and its verifier for nodes.
class SelectionDAGChecker
{
	readonly SelectionDAG mDAG;
	readonly String mErrors;

	public this(SelectionDAG dag, String errors)
	{
		mDAG = dag;
		mErrors = errors;
	}

	void Report(SDNode node, StringView message)
	{
		mErrors.AppendF($"{message}: ");
		scope SelectionDAGDumper(mDAG, mErrors).Node(node);
		mErrors.Append('\n');
	}

	/// Adds a line to the errors for each problem.
	public void Run()
	{
		let nodes = scope HashSet<SDNode>();
		for (var node = mDAG.FirstNode; node != null; node = node.mNextNode)
			nodes.Add(node);
		for (let node in nodes)
		{
			if (CheckOperands(node, nodes))
			{
				CheckTypes(node);
				CheckUses(node);
			}
		}
		if (!mErrors.IsEmpty)
			return;
		CheckCycles();
		CheckEffects(nodes);
	}

	bool CheckOperands(SDNode node, HashSet<SDNode> nodes)
	{
		if (node.mOpcode == ISD.DELETED_NODE)
		{
			Report(node, "deleted node");
			return false;
		}
		int glues = 0;
		for (int i < node.NumOperands)
		{
			let operand = node[i];
			if ((operand.mNode == null) || !nodes.Contains(operand.mNode))
			{
				Report(node, "operand is not in the graph");
				return false;
			}
			if (operand.mResNo >= operand.mNode.NumValues)
			{
				Report(node, "operand is no value of its node");
				return false;
			}
			if (operand.Type == MVT.Glue)
			{
				glues++;
				// These have it behind the chain, with the values that they record at the end.
				if ((i != node.NumOperands - 1) && (node.mOpcode != ISD.PATCHPOINT))
					Report(node, "glue is not the last operand");
			}
		}
		if (glues > 1)
			Report(node, "more than one glue operand");
		return true;
	}

	void CheckUses(SDNode node)
	{
		for (int i < node.NumValues)
		{
			if (node.GetType(i) != MVT.Glue)
				continue;
			if (i != node.NumValues - 1)
				Report(node, "glue is not the last result");
			if (node.HasAnyUseOfValue(i) && !node.HasNUsesOfValue(1, i))
				Report(node, "glue has more than one user");
		}
	}

	void CheckCycles()
	{
		// Removes nodes whose operands are all gone. A cycle stays.
		let missing = scope Dictionary<SDNode, int>();
		let ready = scope List<SDNode>();
		for (var node = mDAG.FirstNode; node != null; node = node.mNextNode)
		{
			missing[node] = node.NumOperands;
			if (node.NumOperands == 0)
				ready.Add(node);
		}
		int done = 0;
		while (!ready.IsEmpty)
		{
			let node = ready.PopBack();
			done++;
			for (let user in node.Users)
			{
				if (--missing[user] == 0)
					ready.Add(user);
			}
		}
		if (done != missing.Count)
		{
			for (let (node, count) in missing)
			{
				if (count > 0)
				{
					Report(node, "node is part of a cycle or behind one");
					return;
				}
			}
		}
	}

	/// What does something besides its value has to lead to the root.
	void CheckEffects(HashSet<SDNode> nodes)
	{
		let live = scope HashSet<SDNode>();
		let work = scope List<SDNode>();
		live.Add(mDAG.Root.mNode);
		work.Add(mDAG.Root.mNode);
		while (!work.IsEmpty)
		{
			let node = work.PopBack();
			for (int i < node.NumOperands)
			{
				if (live.Add(node[i].mNode))
					work.Add(node[i].mNode);
			}
		}
		for (let node in nodes)
		{
			if (live.Contains(node))
				continue;
			let memory = node as MemSDNode;
			let mayWrite = (memory != null) && ((memory.mMMO.mFlags & (.Store | .Volatile)) != 0);
			// What only prepares a register for a dead node is dead with it.
			let isCopy = (node.mOpcode == ISD.CopyToReg) && !((node.NumValues > 1) && node.HasAnyUseOfValue(1));
			let isAsm = ((node.mOpcode == ISD.INLINEASM) || (node.mOpcode == ISD.INLINEASM_BR)) && ((node.GetConstantOperand(3) & 1) != 0);
			if (mayWrite || isCopy || isAsm || (node.mOpcode == ISD.CALLSEQ_START) || (node.mOpcode == ISD.CALLSEQ_END) ||
				(node.mOpcode == ISD.INTRINSIC_VOID) || (node.mOpcode == ISD.BR))
				Report(node, "effect does not lead to the root");
		}
	}

	// Types

	static bool SameShape(EVT a, EVT b) => (a.IsVector == b.IsVector) && (!a.IsVector || (a.Count == b.Count));

	void Expect(bool isRight, SDNode node, StringView message)
	{
		if (!isRight)
			Report(node, message);
	}

	void ExpectCount(SDNode node, int operands) => Expect(node.NumOperands == operands, node, "wrong number of operands");

	void CheckTypes(SDNode node)
	{
		let result = (node.NumValues > 0) ? node.GetType(0) : EVT();
		bool Is(int index, EVT type) => (index < node.NumOperands) && (node[index].Type == type);
		bool IsChain(int index) => Is(index, MVT.Other);

		switch (node.mOpcode)
		{
		case ISD.TokenFactor:
			for (int i < node.NumOperands)
				Expect(IsChain(i), node, "operand is no chain");
		case ISD.ADD, ISD.SUB, ISD.MUL, ISD.SDIV, ISD.UDIV, ISD.SREM, ISD.UREM, ISD.AND, ISD.OR, ISD.XOR, ISD.SMIN, ISD.SMAX, ISD.UMIN, ISD.UMAX,
			ISD.MULHS, ISD.MULHU, ISD.SADDSAT, ISD.UADDSAT, ISD.SSUBSAT, ISD.USUBSAT, ISD.ABDS, ISD.ABDU, ISD.AVGFLOORS, ISD.AVGFLOORU, ISD.AVGCEILS, ISD.AVGCEILU:
			ExpectCount(node, 2);
			Expect(result.IsInteger && Is(0, result) && Is(1, result), node, "operands of an integer operation have another type");
		case ISD.FADD, ISD.FSUB, ISD.FMUL, ISD.FDIV, ISD.FREM, ISD.FMINNUM, ISD.FMAXNUM, ISD.FMINIMUM, ISD.FMAXIMUM, ISD.FMINIMUMNUM, ISD.FMAXIMUMNUM, ISD.FPOW,
			ISD.FATAN2:
			ExpectCount(node, 2);
			Expect(result.IsFloatingPoint && Is(0, result) && Is(1, result), node, "operands of a floating-point operation have another type");
		case ISD.FMA, ISD.FMAD, ISD.FMULADD:
			ExpectCount(node, 3);
			Expect(result.IsFloatingPoint && Is(0, result) && Is(1, result) && Is(2, result), node, "operands of a floating-point operation have another type");
		case ISD.FNEG, ISD.FABS, ISD.FSQRT, ISD.FSIN, ISD.FCOS, ISD.FCEIL, ISD.FFLOOR, ISD.FTRUNC, ISD.FRINT, ISD.FNEARBYINT, ISD.FROUND, ISD.FROUNDEVEN, ISD.FEXP,
			ISD.FEXP2, ISD.FLOG, ISD.FLOG2, ISD.FLOG10, ISD.FCANONICALIZE:
			ExpectCount(node, 1);
			Expect(result.IsFloatingPoint && Is(0, result), node, "operand of a floating-point operation has another type");
		case ISD.CTPOP, ISD.CTLZ, ISD.CTTZ, ISD.CTLZ_ZERO_UNDEF, ISD.CTTZ_ZERO_UNDEF, ISD.BSWAP, ISD.BITREVERSE, ISD.ABS:
			ExpectCount(node, 1);
			Expect(result.IsInteger && Is(0, result), node, "operand of an integer operation has another type");
		case ISD.FREEZE:
			ExpectCount(node, 1);
			Expect(Is(0, result), node, "freeze changes the type");
		case ISD.SHL, ISD.SRL, ISD.SRA, ISD.ROTL, ISD.ROTR:
			ExpectCount(node, 2);
			Expect(result.IsInteger && Is(0, result) && node[1].Type.IsInteger && SameShape(result, node[1].Type), node, "wrong types of a shift");
			// Every amount has to fit.
			Expect(result.IsVector || (node[1].Type.Bits >= 32 - APInt(32, (uint64)result.Bits - 1).CountLeadingZeros()), node, "type of a shift amount is too small");
			Expect(!result.IsVector || Is(1, result), node, "shift amounts of a vector have another type");
		case ISD.FSHL, ISD.FSHR:
			ExpectCount(node, 3);
			Expect(result.IsInteger && Is(0, result) && Is(1, result) && node[2].Type.IsInteger, node, "wrong types of a funnel shift");
		case ISD.SIGN_EXTEND, ISD.ZERO_EXTEND, ISD.ANY_EXTEND, ISD.TRUNCATE:
			ExpectCount(node, 1);
			let from = node[0].Type;
			Expect(result.IsInteger && from.IsInteger && SameShape(result, from), node, "wrong types of an integer conversion");
			Expect((node.mOpcode == ISD.TRUNCATE) ? (result.ScalarBits < from.ScalarBits) : (result.ScalarBits > from.ScalarBits), node, "wrong direction of a conversion");
		case ISD.FP_EXTEND, ISD.FP_ROUND:
			ExpectCount(node, (node.mOpcode == ISD.FP_ROUND) ? 2 : 1);
			let from = node[0].Type;
			Expect(result.IsFloatingPoint && from.IsFloatingPoint && SameShape(result, from), node, "wrong types of a floating-point conversion");
			Expect((node.mOpcode == ISD.FP_ROUND) ? (result.ScalarBits <= from.ScalarBits) : (result.ScalarBits > from.ScalarBits), node, "wrong direction of a conversion");
		case ISD.SINT_TO_FP, ISD.UINT_TO_FP:
			ExpectCount(node, 1);
			Expect(result.IsFloatingPoint && node[0].Type.IsInteger && SameShape(result, node[0].Type), node, "wrong types of a conversion");
		case ISD.FP_TO_SINT, ISD.FP_TO_UINT:
			ExpectCount(node, 1);
			Expect(result.IsInteger && node[0].Type.IsFloatingPoint && SameShape(result, node[0].Type), node, "wrong types of a conversion");
		case ISD.BITCAST:
			ExpectCount(node, 1);
			Expect((result.Bits == node[0].Type.Bits) && (result != node[0].Type), node, "wrong types of a bitcast");
		case ISD.SETCC:
			Expect((node.NumOperands == 3) && (node[2].mNode is CondCodeSDNode), node, "comparison without a condition");
			Expect((node[0].Type == node[1].Type) && result.IsInteger && SameShape(result, node[0].Type), node, "wrong types of a comparison");
			let condition = ((CondCodeSDNode)node[2].mNode).mCondition;
			Expect(!node[0].Type.IsInteger || condition.IsSignedInt || condition.IsUnsignedInt || condition.IsIntEquality, node, "condition does not fit integers");
		case ISD.SELECT, ISD.VSELECT:
			ExpectCount(node, 3);
			Expect(Is(1, result) && Is(2, result) && node[0].Type.IsInteger, node, "wrong types of a select");
			Expect((node.mOpcode == ISD.VSELECT) ? SameShape(result, node[0].Type) : !node[0].Type.IsVector, node, "condition of a select has another number of elements");
		case ISD.BUILD_VECTOR:
			Expect(result.IsVector && (result.Count == node.NumOperands), node, "wrong number of elements");
			for (int i < node.NumOperands)
			{
				let type = node[i].Type;
				// Integers may be wider and get truncated.
				Expect((type == node[0].Type) && ((type == result.Scalar) || (result.IsInteger && type.IsInteger && (type.Bits >= result.ScalarBits))), node, "wrong type of an element");
			}
		case ISD.CONCAT_VECTORS:
			int count = 0;
			for (int i < node.NumOperands)
			{
				Expect(node[i].Type.IsVector && (node[i].Type == node[0].Type) && (node[i].Type.Scalar == result.Scalar), node, "wrong type of a part");
				count += node[i].Type.Count;
			}
			Expect(count == result.Count, node, "wrong number of elements");
		case ISD.EXTRACT_SUBVECTOR:
			ExpectCount(node, 2);
			Expect(result.IsVector && (result.Scalar == node[0].Type.Scalar) && (node[1].mNode is ConstantSDNode), node, "wrong types of a subvector");
			Expect((int)node.GetConstantOperand(1) + result.Count <= node[0].Type.Count, node, "subvector is outside");
			Expect((int)node.GetConstantOperand(1) % result.Count == 0, node, "subvector is not aligned");
		case ISD.INSERT_SUBVECTOR:
			ExpectCount(node, 3);
			Expect(Is(0, result) && (node[1].Type.Scalar == result.Scalar) && (node[2].mNode is ConstantSDNode), node, "wrong types of a subvector");
			Expect((int)node.GetConstantOperand(2) + node[1].Type.Count <= result.Count, node, "subvector is outside");
		case ISD.EXTRACT_VECTOR_ELT:
			ExpectCount(node, 2);
			let element = node[0].Type.Scalar;
			Expect((result == element) || (result.IsInteger && element.IsInteger && (result.Bits >= element.Bits)), node, "wrong type of an element");
		case ISD.INSERT_VECTOR_ELT:
			ExpectCount(node, 3);
			Expect(Is(0, result) && ((node[1].Type == result.Scalar) || (result.IsInteger && (node[1].Type.Bits >= result.ScalarBits))), node, "wrong type of an element");
		case ISD.VECTOR_SHUFFLE:
			Expect(result.IsVector && Is(0, result) && Is(1, result), node, "wrong types of a shuffle");
			for (int i < result.Count)
				Expect(((ShuffleVectorSDNode)node).Mask[i] < 2 * result.Count, node, "mask of a shuffle is outside");
		case ISD.LOAD:
			let load = (LoadSDNode)node;
			Expect(IsChain(0) && node[1].Type.IsInteger && (node.GetType(node.NumValues - 1) == MVT.Other), node, "wrong types of a load");
			Expect((load.ExtensionType == .NonExtLoad) ? (result == load.mMemoryVT) : (load.mMemoryVT.ScalarBits < result.ScalarBits), node, "wrong memory type of a load");
			Expect(load.mMMO.IsLoad, node, "memory operand of a load");
		case ISD.STORE:
			let store = (StoreSDNode)node;
			Expect(IsChain(0) && node[2].Type.IsInteger && (result == MVT.Other), node, "wrong types of a store");
			Expect(store.IsTruncatingStore ? (store.mMemoryVT.ScalarBits < node[1].Type.ScalarBits) : (store.mMemoryVT == node[1].Type), node, "wrong memory type of a store");
			Expect(store.mMMO.IsStore, node, "memory operand of a store");
		case ISD.CopyToReg:
			Expect((node.NumOperands >= 3) && IsChain(0) && (node[1].mNode is RegisterSDNode) && (result == MVT.Other), node, "wrong types of a copy");
			CheckRegister(node, node[1], node[2].Type);
		case ISD.CopyFromReg:
			Expect((node.NumOperands >= 2) && IsChain(0) && (node[1].mNode is RegisterSDNode), node, "wrong types of a copy");
			CheckRegister(node, node[1], result);
		case ISD.BR:
			Expect((node.NumOperands == 2) && IsChain(0) && (node[1].mNode is BasicBlockSDNode), node, "wrong branch");
		case ISD.BRCOND:
			Expect((node.NumOperands == 3) && IsChain(0) && node[1].Type.IsScalarInteger && (node[2].mNode is BasicBlockSDNode), node, "wrong conditional branch");
		case ISD.BRIND:
			Expect((node.NumOperands == 2) && IsChain(0) && node[1].Type.IsScalarInteger, node, "wrong indirect branch");
		case ISD.SADDO, ISD.UADDO, ISD.SSUBO, ISD.USUBO, ISD.SMULO, ISD.UMULO:
			Expect((node.NumValues == 2) && Is(0, result) && Is(1, result) && SameShape(result, node.GetType(1)), node, "wrong types of an operation with overflow");
		case ISD.MERGE_VALUES:
			Expect(node.NumValues == node.NumOperands, node, "wrong number of values");
			for (int i < Math.Min(node.NumValues, node.NumOperands))
				Expect(node[i].Type == node.GetType(i), node, "merged value has another type");
		case ISD.CALLSEQ_START, ISD.CALLSEQ_END:
			Expect(IsChain(0) && (node.NumValues == 2), node, "wrong types of a call sequence");
		default:
		}
	}

	void CheckRegister(SDNode node, SDValue operand, EVT type)
	{
		let register = ((RegisterSDNode)operand.mNode).mRegister;
		Expect(operand.Type == type, node, "register and value have different types");
		if (!register.IsVirtual)
			return;
		let func = mDAG.mMF;
		let regClass = func.mRegInfo.GetClass(register);
		if ((regClass != null) && type.IsSimple && (type != MVT.Untyped))
			Expect(TargetRegisterInfo.HasType(regClass, type.Simple), node, "register class cannot hold the type");
	}
}
