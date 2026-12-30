// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Transforms/Utils/UnifyFunctionExitNodes.cpp
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.IR;
using BeefLLVM.Passes;

namespace BeefLLVM.Transforms.Utils;

/// mergereturn: leaves a function with at most one ret and one unreachable.
class UnifyFunctionExitNodesPass : FunctionPass
{
	public override PreservedAnalyses Run(IRFunction func, AnalysisManager analyses)
	{
		bool changed = Unify(func, .Unreachable, "UnifiedUnreachableBlock");
		changed |= Unify(func, .Ret, "UnifiedReturnBlock");
		return changed ? .None() : .All();
	}

	static bool Unify(IRFunction func, Opcode opcode, StringView name)
	{
		let blocks = scope List<BasicBlock>();
		for (let block in func.Blocks)
		{
			if (block.Terminator.mOpcode == opcode)
				blocks.Add(block);
		}
		if (blocks.Count <= 1)
			return false;

		let voidType = func.Context.VoidType;
		let exit = func.AddBlock(name);
		PHINode phi = null;
		if ((opcode == .Ret) && !func.ReturnType.IsVoid)
		{
			phi = new PHINode(func.ReturnType);
			exit.Insert(phi);
			func.mSymbols.SetName(phi, "UnifiedRetVal");
			exit.Insert(new Instruction(.Ret, voidType, phi));
		}
		else
			exit.Insert(new Instruction(opcode, voidType));
		for (let block in blocks)
		{
			phi?.AddIncoming(block.mLast.GetOperand(0), block);
			block.mLast.EraseFromParent();
			block.Insert(new Instruction(.Br, voidType, exit));
		}
		return true;
	}
}
