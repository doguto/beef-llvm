// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Tests of the port of llvm/lib/Target/X86/X86ISelDAGToDAG.cpp and of its table
using System;
using BeefLLVM.ADT;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Selects instructions for small graphs. The expected ones are what upstream's llc takes for the same expressions.
static class X86ISelDAGToDAGTests
{
	class TestMachine : TargetMachine
	{
	}

	class Graph
	{
		public SelectionDAG mDAG;
		public MachineFunction mFunc;
		public SDValue mChain;

		/// The value of an argument in a register.
		public SDValue Register(EVT type)
		{
			let regClass = (type == MVT.i64) ? X86RegClass.GR64 : (type == MVT.i32) ? X86RegClass.GR32 : X86RegClass.VR128;
			let register = mFunc.mRegInfo.CreateVirtual(mFunc.mRegisterInfo.GetRegClass(regClass));
			let copy = mDAG.GetCopyFromReg(mChain, .(), register, type);
			mChain = copy.GetValue(1);
			return copy;
		}

		public SDValue Constant(uint64 value, EVT type) => mDAG.GetConstant(value, .(), type);
		public SDValue Binary(int32 opcode, SDValue a, SDValue b) => mDAG.GetNode(opcode, .(), a.Type, a, b);

		public SDValue Load(EVT type, SDValue pointer)
		{
			let load = mDAG.GetLoad(type, .(), mChain, pointer, .(), type.IsVector ? 16 : 4);
			mChain = load.GetValue(1);
			return load;
		}
	}

	/// The machine nodes for the result of build have to come out as expected, operands before their users, and also the instructions that the
	/// scheduler makes of them if scheduled is given.
	static void Check(StringView expected, delegate SDValue(Graph) build, StringView features = "", StringView scheduled = "")
	{
		let context = scope Context();
		let module = new Module(context, "test");
		module.mTargetTriple.Set("x86_64-unknown-linux-gnu");
		module.mDataLayout.Parse(X86TargetMachine.cDataLayout, scope .()).Get();
		let source = module.AddFunction("f", context.GetFunction(context.VoidType, .()));
		if (!features.IsEmpty)
			source.AddFnAttr("target-features", features);
		let mcContext = scope MCContext(scope X86ELFMCAsmInfo(), X86MCTargetDesc.RegisterInfo);
		let machine = scope TestMachine();
		machine.mTriple.Set(module.mTargetTriple);
		let features2 = scope X86Subtarget(source, null, machine);
		let func = scope MachineFunction(source, mcContext, scope X86CodeGenSubtarget(features2));
		let dag = scope SelectionDAG(func, scope X86TargetLowering(features2), scope SelectionDAGTargetInfo(), .Default);
		let graph = scope Graph() { mDAG = dag, mFunc = func, mChain = dag.EntryNode };
		let value = build(graph);
		let regClass = value.Type.IsVector ? X86RegClass.VR128 : (value.Type == MVT.i64) ? X86RegClass.GR64 : X86RegClass.GR32;
		dag.SetRoot(dag.GetCopyToReg(graph.mChain, .(), func.mRegInfo.CreateVirtual(func.mRegisterInfo.GetRegClass(regClass)), value));

		let selector = scope X86DAGToDAGISel(machine, .Default);
		selector.SetFunction(func, dag);
		selector.DoInstructionSelection();
		dag.AssignTopologicalOrder();
		let text = scope String();
		for (var node = dag.FirstNode; node != null; node = node.mNextNode)
		{
			if (node.IsMachineOpcode)
				text.AppendF("{}{}", text.IsEmpty ? "" : " ", func.mInstrInfo.GetName(node.MachineOpcode));
			else
				Test.Assert((node.mOpcode < ISD.BUILTIN_OP_END) && !node.IsTargetOpcode);
		}
		if (text != expected)
			Test.FatalError(scope $"got '{text}' instead of '{expected}'");
		if (scheduled.IsEmpty)
			return;

		let block = func.AddBlock();
		let scheduler = scope ScheduleDAGRRList(func);
		scheduler.Run(dag, block);
		scheduler.EmitSchedule(null);
		text.Clear();
		for (let inst in block.Instructions)
			text.AppendF("{}{}", text.IsEmpty ? "" : " ", func.mInstrInfo.GetName(inst.Opcode));
		if (text != scheduled)
			Test.FatalError(scope $"got the schedule '{text}' instead of '{scheduled}'");
	}

	[Test]
	static void TestIntegers()
	{
		Check("ADD32ri", scope (g) => g.Binary(ISD.ADD, g.Register(MVT.i32), g.Constant(5, MVT.i32)));
		Check("ADD64rr", scope (g) => g.Binary(ISD.ADD, g.Register(MVT.i64), g.Register(MVT.i64)));
		Check("INC32r", scope (g) => g.Binary(ISD.ADD, g.Register(MVT.i32), g.Constant(1, MVT.i32)));
		Check("NOT32r", scope (g) => g.Binary(ISD.XOR, g.Register(MVT.i32), g.Constant(0xFFFFFFFF, MVT.i32)));
		Check("IMUL32rri", scope (g) => g.Binary(ISD.MUL, g.Register(MVT.i32), g.Constant(100, MVT.i32)));
		Check("MOV32r0", scope (g) => g.Constant(0, MVT.i32));
		Check("MOV64ri", scope (g) => g.Constant(0x123456789ABCDEF, MVT.i64));
	}

	[Test]
	static void TestAddresses()
	{
		// x + 4 * y + 7
		Check("LEA64r", scope (g) =>
			{
				let shift = g.mDAG.GetNode(ISD.SHL, .(), MVT.i64, g.Register(MVT.i64), g.Constant(2, MVT.i8));
				return g.Binary(ISD.ADD, g.Binary(ISD.ADD, g.Register(MVT.i64), shift), g.Constant(7, MVT.i64));
			});
		Check("MOV32rm", scope (g) => g.Load(MVT.i32, g.Binary(ISD.ADD, g.Register(MVT.i64), g.Constant(8, MVT.i64))));
		Check("ADD32rm", scope (g) => g.Binary(ISD.ADD, g.Register(MVT.i32), g.Load(MVT.i32, g.Register(MVT.i64))));
	}

	[Test]
	static void TestVectors()
	{
		Check("PADDDrr", scope (g) => g.Binary(ISD.ADD, g.Register(MVT.v4i32), g.Register(MVT.v4i32)));
		Check("PADDDrm", scope (g) => g.Binary(ISD.ADD, g.Register(MVT.v4i32), g.Load(MVT.v4i32, g.Register(MVT.i64))));
		Check("VPADDDrr", scope (g) => g.Binary(ISD.ADD, g.Register(MVT.v4i32), g.Register(MVT.v4i32)), "+avx");
	}

	/// A copy from the register of an argument to another virtual register needs no instruction, but the one of the result does.
	[Test]
	static void TestSchedule()
	{
		Check("ADD32ri", scope (g) => g.Binary(ISD.ADD, g.Register(MVT.i32), g.Constant(5, MVT.i32)), "", "ADD32ri");
		Check("MOV32rm", scope (g) => g.Load(MVT.i32, g.Binary(ISD.ADD, g.Register(MVT.i64), g.Constant(8, MVT.i64))), "", "MOV32rm");
	}

	/// The flags of the first comparison are needed before and after the second one, which overwrites them. So the first one is done twice.
	[Test]
	static void TestLiveFlags()
	{
		Check("CMP32rr CMP32rr CMOV32rr CMOV32rr CMOV32rr", scope (g) =>
			{
				let x = g.Register(MVT.i32);
				let y = g.Register(MVT.i32);
				let z = g.Register(MVT.i32);
				let first = g.mDAG.GetNode(X86ISD.CMP, .(), MVT.i32, x, y);
				let second = g.mDAG.GetNode(X86ISD.CMP, .(), MVT.i32, y, z);
				SDValue Select(SDValue a, SDValue b, int condition, SDValue flags) =>
					g.mDAG.GetNode(X86ISD.CMOV, .(), MVT.i32, a, b, g.mDAG.GetTargetConstant((.)condition, .(), MVT.i8), flags);
				return Select(Select(Select(x, y, X86.COND_E, first), z, X86.COND_L, second), y, X86.COND_B, first);
			}, "", "CMP32rr CMOV32rr CMP32rr CMOV32rr CMP32rr CMOV32rr");
	}
}
