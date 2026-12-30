// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
using System;
using System.Collections;
using BeefLLVM.ADT;
using BeefLLVM.IR;

namespace blfuzz;

/// Builds a module through the API, without the parser, that uses most kinds of types, values and instructions.
static class IRSample
{
	public static void Print(String output)
	{
		let context = scope Context();
		let module = new Module(context, "sample");
		let builder = scope IRBuilder(context);
		let i1 = context.Int1Type, i8 = context.Int8Type, i32 = context.Int32Type, i64 = context.Int64Type;
		let f64 = context.DoubleType, ptr = context.GetPointer();
		Value I32(uint64 value) => context.GetInt(i32, value);
		Value I64(uint64 value) => context.GetInt(i64, value);

		String error = scope .();
		module.mDataLayout.Parse("e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128", error).IgnoreError();
		module.mTargetTriple.Set("x86_64-unknown-linux-gnu");
		module.mInlineAsm.Set(".globl foo\n");

		let node = context.CreateStruct("node");
		node.SetBody(IRType[?](i32, ptr, context.GetArray(i8, 3)), false);
		let unnamed = context.CreateStruct("");
		unnamed.SetBody(IRType[?](node, context.GetStruct(IRType[?](i1, f64), true)), false);
		let opaque = context.CreateStruct("weird name\"");

		// Globals
		let text = module.AddGlobal("text", context.GetArray(i8, 4), true, .Private, context.GetString("a\"\n\0"));
		text.mUnnamedAddr = .Global;
		text.mAlign = 1;
		let nodes = module.AddGlobal("nodes", unnamed, false, .Internal, context.GetNull(unnamed));
		nodes.mSection = new .("data.rel");
		module.AddGlobal("opaque", opaque, false, .External, null);
		let gep = context.GetGEPExpr(node, Constant[?](nodes, (Constant)I64(1), (Constant)I32(1)), .InBounds | .NUW);
		module.AddGlobal("address", ptr, false, .External, gep);
		module.AddGlobal("cast", i64, false, .WeakODR, context.GetExpr(.PtrToInt, i64, Constant[?](nodes)));
		let vector = context.GetVector(i32, 4);
		module.AddGlobal("vec", vector, true, .External,
			context.GetAggregate(vector, Constant[?]((Constant)I32(1), context.GetUndef(i32), context.GetPoison(i32), (Constant)I32((uint32)-4))));
		module.AddGlobal("splat", vector, true, .External, context.GetSplat(vector, (Constant)I32(7)));
		module.AddGlobal("half", context.GetSimple(.Half), true, .External, context.GetFP(context.GetSimple(.Half), APFloat.FromDouble(0.1).Convert(.Half)));
		module.AddGlobal("wide", context.GetInt(200), true, .External, context.GetAllOnes(context.GetInt(200)));
		module.AddIndirect("alias", false, i64, .External, module.GetNamed("cast"));
		let tls = module.AddGlobal("tls", i32, false, .Internal, (Constant)I32(0));
		tls.mThreadLocal = .InitialExec;

		// Declarations
		let printf = module.AddFunction("printf", context.GetFunction(i32, IRType[?](ptr), true));
		let attrs = scope AttrBuilder();
		attrs.Add(new IRAttribute(.NoFree));
		printf.mAttributes.SetParam(0, attrs.Build(context));
		attrs.Add(new IRAttribute(.NoUnwind));
		attrs.Add(new IRAttribute("frame-pointer", "all"));
		attrs.Add(new IRAttribute(.Memory, IRAttribute.UniformMemory(1)));
		printf.mAttributes.mFn = attrs.Build(context);
		let personality = module.AddFunction("__gxx_personality_v0", context.GetFunction(i32, default, true));

		// A loop with memory, calls, a switch and exception handling.
		let main = module.AddFunction("main", context.GetFunction(i32, IRType[?](i32, ptr)), .External);
		main.Personality = personality;
		main.mSymbols.SetName(main.mArgs[0], "argc");
		attrs.Add(new IRAttribute(.NoUndef));
		attrs.Add(new IRAttribute(.Alignment, 8));
		attrs.Add(new IRAttribute(.Dereferenceable, 16));
		main.mAttributes.SetParam(1, attrs.Build(context));
		let entry = main.AddBlock("entry"), loop = main.AddBlock("loop"), body = main.AddBlock(), exit = main.AddBlock("exit"),
			landing = main.AddBlock("landing"), done = main.AddBlock("done");
		builder.SetInsertPoint(entry);
		let slot = builder.Alloca(node, 8, "slot");
		builder.Store(main.mArgs[0], slot, 4).mFlags = .Volatile;
		let count = builder.Load(i32, slot, 4);
		builder.Br(loop);

		builder.SetInsertPoint(loop);
		let index = builder.Phi(i32, "i");
		index.AddIncoming(I32(0), entry);
		let next = builder.Binary(.Add, index, I32(1), "i", .NUW | .NSW);
		builder.CondBr(builder.Compare(.ISLT, next, count, "again"), body, exit);

		builder.SetInsertPoint(body);
		index.AddIncoming(next, body);
		let half = builder.Binary(.UDiv, next, I32(2), "", .Exact);
		let real = builder.Cast(.SIToFP, half, f64);
		let product = builder.Binary(.FMul, real, context.GetFP(f64, APFloat.FromDouble(0.1)), "product", .FastMath);
		let negated = builder.FNeg(product);
		negated.mFlags = .NoNaNs | .NoSignedZeros;
		let ordered = builder.Compare(.UNE, negated, context.GetFP(f64, .Infinity(.Double)));
		let picked = builder.Select(ordered, half, next);
		let lanes = builder.InsertElement(context.GetPoison(vector), picked, I32(0));
		let shuffled = builder.Shuffle(lanes, context.GetPoison(vector), int32[?](0, 0, -1, 3, 1));
		let lane = builder.ExtractElement(shuffled, I64(1));
		let field = builder.GEP(node, slot, Value[?](I64(0), I32(2), I64(1)), "field", .InBounds);
		builder.Store(builder.Cast(.Trunc, lane, i8), field, 1);
		let pair = builder.InsertValue(context.GetUndef(context.GetStruct(IRType[?](i32, i8))), lane, uint32[?](0));
		let call = builder.Call(printf, Value[?](text, builder.ExtractValue(pair, uint32[?](0))));
		call.mTailKind = .Tail;
		attrs.Add(new IRAttribute(.NoUnwind));
		call.mAttributes.mFn = attrs.Build(context);
		call.SetMetadata((int)MDKind.Range, context.GetTuple(context.GetValueMetadata(I32(0)), context.GetValueMetadata(I32(9))));
		let old = builder.Insert(new MemoryInst(.AtomicRMW, i32, tls, call) { mAlign = 4, mOrdering = .SequentiallyConsistent, mOperation = .UMax });
		builder.Insert(new MemoryInst(.AtomicCmpXchg, context.GetStruct(IRType[?](i32, i1)), tls, old, call)
			{ mAlign = 4, mOrdering = .AcquireRelease, mFailureOrdering = .Monotonic, mWeak = true, mSyncScope = new .("singlethread") });
		builder.Insert(new MemoryInst(.Fence, context.VoidType) { mOrdering = .Release });
		builder.Br(loop);

		builder.SetInsertPoint(exit);
		let choice = builder.Switch(next, done);
		choice.AddOperand(I32(3));
		choice.AddOperand(landing);
		// Unreachable landing pads need an invoke, so the switch case is moved to one.
		let invoking = main.AddBlock("invoking");
		choice.SetSuccessor(1, invoking);
		builder.SetInsertPoint(invoking);
		let invoked = builder.Invoke(printf.mValueType, printf, Value[?](text), done, landing);
		invoked.AddBundle("deopt", Value[?](I32(1), slot));

		builder.SetInsertPoint(landing);
		let pad = builder.Insert(new LandingPadInst(context.GetStruct(IRType[?](ptr, i32))) { mCleanup = true });
		pad.AddOperand(context.GetNull(ptr));
		builder.Insert(new Instruction(.Resume, context.VoidType, pad));

		builder.SetInsertPoint(done);
		let assembly = context.Own(new InlineAsm(ptr));
		assembly.mAsm = new .("nop");
		assembly.mConstraints = new .("~{memory}");
		assembly.mSideEffect = true;
		builder.Call(context.GetFunction(context.VoidType, default), assembly, default);
		builder.Ret(I32(0));

		// Replacing and erasing keep the lists consistent.
		let dead = builder.mBlock.mFirst;
		let temporary = new Instruction(.Freeze, i32, next);
		temporary.InsertBefore(dead);
		let user = new Instruction(.Xor, i32, temporary, temporary);
		user.InsertAfter(temporary);
		temporary.ReplaceAllUsesWith(next);
		temporary.EraseFromParent();
		Runtime.Assert(user.GetOperand(1) == next);
		user.EraseFromParent();

		let version = context.GetTuple(context.GetValueMetadata(I32(1)), context.GetMDString("wchar_size"), context.GetValueMetadata(I32(4)));
		module.GetOrAddNamedMetadata("llvm.module.flags").mOperands.Add(version);
		module.ToString(output);
	}
}
