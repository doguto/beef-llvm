// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the use of ModuleSlotTracker in llvm/lib/CodeGen/MachineModuleSlotTracker.cpp
using System;
using System.Collections;

namespace BeefLLVM.IR;

/// For text that refers to values of a module by the numbers they have in its text.
extension AsmWriter
{
	int mModuleNodeCount;
	IRFunction mCurrentFunction;

	/// Numbers everything in the module. It must not change afterwards.
	public static AsmWriter ForModule(Module module)
	{
		let writer = new AsmWriter(module, null);
		for (let func in module.mFunctions)
			writer.AssignMetadataSlots(func);
		writer.mModuleNodeCount = writer.mNodes.Count;
		return writer;
	}

	/// Changes where the text goes.
	public String Output
	{
		get => mOut;
		set => mOut = value;
	}

	/// Numbers the values of one function and forgets those of the last one, together with the nodes added for it.
	public void EnterFunction(IRFunction func)
	{
		while (mNodes.Count > mModuleNodeCount)
			mNodeSlots.Remove(mNodes.PopBack());
		mCurrentFunction = func;
		AssignLocalSlots(func);
	}

	/// Numbers a node that the module does not refer to.
	public void AddNodeOfFunction(MDNode node) => AddNode(node);

	/// The definitions of the nodes added since EnterFunction.
	public void GetNodesOfFunction(List<String> definitions)
	{
		let saved = mOut;
		for (int i = mModuleNodeCount; i < mNodes.Count; i++)
		{
			mOut = new String()..AppendF($"!{i} = {mNodes[i].mDistinct ? "distinct " : ""}");
			WriteNodeBody(mNodes[i]);
			definitions.Add(mOut);
		}
		mOut = saved;
	}

	/// Appends an instruction of the current function.
	public void WriteNumbered(Instruction inst, String text)
	{
		mOut = text;
		WriteInstruction(inst);
		mOut = null;
	}

	/// Appends the definition of a global value or the constant with its type.
	public void WriteDefinition(Constant constant, String text)
	{
		mOut = text;
		if (let global = constant as GlobalVariable)
			WriteGlobal(global);
		else if (let func = constant as IRFunction)
			WriteFunction(func);
		else if (let indirect = constant as GlobalIndirect)
			WriteIndirect(indirect);
		else
			WriteOperand(constant, true);
		if (text.EndsWith('\n'))
			text.RemoveFromEnd(1);
		mOut = null;
	}

	public void WriteReference(Metadata metadata) => WriteMetadata(metadata);

	/// The number of an unnamed argument, block or instruction, -1 if it has none.
	public int GetLocalSlot(Value value) => mLocalSlots.TryGetValue(value, let slot) ? slot : -1;

	/// The name of a block after "%ir-block.". It may be in another function.
	public void WriteBlockName(BasicBlock block)
	{
		if (block.HasName)
		{
			AppendName(block.Name, mOut);
			return;
		}
		let start = mOut.Length;
		WriteOperand(block, false);
		if (mOut[start] == '%')
			mOut.Remove(start, 1);
	}
}
