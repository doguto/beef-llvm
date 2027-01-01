// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
using System;
using BeefLLVM.ADT;
using BeefLLVM.Analysis;
using BeefLLVM.AsmParser;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;

namespace BeefLLVM.Target;

/// Selects instructions for small functions. The expected ones are those of upstream's llc -stop-after=finalize-isel.
static class X86SelectDAGTests
{
	/// Blocks are separated by a bar.
	public static void Check(StringView body, StringView expected)
	{
		let context = scope Context();
		let error = scope String();
		if (!(LLParser.Parse(context, body, "test", error, scope => X86TargetMachine.GetDataLayout) case .Ok(let module)))
			Test.FatalError(scope $"cannot parse the test: {error}");
		module.mTargetTriple.Set("x86_64-unknown-linux-gnu");
		let mcContext = scope MCContext(scope X86ELFMCAsmInfo(), X86MCTargetDesc.RegisterInfo);
		let text = scope String();
		IRFunction source = null;
		for (let func in module.mFunctions)
		{
			if (func.mFirst != null)
				source = func;
		}
		X86SelectDAG.Run(source, mcContext, scope X86ELFMachine(module), scope AnalysisManager(), scope (func) =>
			{
				for (var block = func.FirstBlock; block != null; block = block.mNext)
				{
					if (block.mPrev != null)
						text.Append(" |");
					for (let inst in block.Instructions)
						text.AppendF("{}{}", text.IsEmpty ? "" : " ", func.mInstrInfo.GetName(inst.Opcode));
				}
			});
		if (text != expected)
			Test.FatalError(scope $"got '{text}' instead of '{expected}'");
	}

	[Test]
	static void TestRegisters()
	{
		Check("define i32 @f(i32 %a, i32 %b) {\n  %s = add i32 %a, %b\n  %m = mul i32 %s, %a\n  ret i32 %m\n}", "COPY COPY ADD32rr IMUL32rr COPY RET");
		Check("define double @f(double %a, double %b) {\n  %r = fadd double %a, %b\n  ret double %r\n}", "COPY COPY ADDSDrr COPY RET");
		Check("define <4 x i32> @f(<4 x i32> %a, <4 x i32> %b) {\n  %r = add <4 x i32> %a, %b\n  ret <4 x i32> %r\n}", "COPY COPY PADDDrr COPY RET");
	}

	[Test]
	static void TestMemory()
	{
		Check("""
			define i64 @f(ptr %p, i64 %i) {
			  %q = getelementptr i64, ptr %p, i64 %i
			  %v = load i64, ptr %q
			  store i64 %i, ptr %p
			  ret i64 %v
			}
			""", "COPY COPY MOV64rm MOV64mr COPY RET");
		Check("""
			declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
			define void @f(ptr %a, ptr %b) {
			  call void @llvm.memcpy.p0.p0.i64(ptr %a, ptr %b, i64 24, i1 false)
			  ret void
			}
			""", "COPY COPY MOV64rm MOV64mr MOV64rm MOV64rm MOV64mr MOV64mr RET");
	}

	[Test]
	static void TestCalls()
	{
		Check("""
			declare i32 @g(i32, ptr)
			define i32 @f(i32 %a) {
			  %x = alloca i32
			  store i32 %a, ptr %x
			  %r = call i32 @g(i32 %a, ptr %x)
			  %v = load i32, ptr %x
			  %t = add i32 %r, %v
			  ret i32 %t
			}
			""", "COPY MOV32mr ADJCALLSTACKDOWN64 LEA64r COPY COPY CALL64pcrel32 ADJCALLSTACKUP64 COPY ADD32rm COPY RET");
		Check("""
			declare i32 @g(i32, ptr)
			define i32 @f(i32 %a, ptr %b) {
			  %r = tail call i32 @g(i32 %a, ptr %b)
			  ret i32 %r
			}
			""", "COPY COPY COPY COPY TCRETURNdi64");
	}
}
