// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
using System;
using System.Collections;
using BeefLLVM.BinaryFormat;
using BeefLLVM.MC;
using BeefLLVM.Target;

namespace blfuzz;

/// Object files made through the streamer interface.
class ObjectSample
{
	const int cRAX = 0;
	const int cRBX = 3;
	const int cRBP = 6;
	const int cRSP = 7;
	const int cRIP = 16;
	const int cPersonalityEncoding = MCDwarf.DW_EH_PE_indirect | MCDwarf.DW_EH_PE_pcrel | MCDwarf.DW_EH_PE_sdata4;
	const int cPCRel4 = MCDwarf.DW_EH_PE_pcrel | MCDwarf.DW_EH_PE_sdata4;

	MCContext mContext;
	MCStreamer mOut;
	MCObjectFileInfo mSections;

	this(MCContext context, MCStreamer streamer)
	{
		mContext = context;
		mOut = streamer;
		mSections = context.ObjectFileInfo;
	}

	MCSymbol Symbol(StringView name) => mContext.GetOrCreateSymbol(name);
	MCExpr Ref(MCSymbol symbol, uint16 specifier = X86.S_None) => MCSymbolRefExpr.Create(symbol, mContext, specifier);
	MCExpr Ref(StringView name, uint16 specifier = X86.S_None) => Ref(Symbol(name), specifier);
	MCExpr Const(int64 value) => MCConstantExpr.Create(value, mContext);
	MCExpr Plus(MCExpr expr, int64 offset) => MCBinaryExpr.CreateAdd(expr, Const(offset), mContext);
	MCExpr Difference(MCSymbol hi, MCSymbol lo) => MCBinaryExpr.CreateSub(hi, lo, mContext);

	void Emit(uint16 opcode, params Span<MCOperand> operands)
	{
		let inst = scope MCInst(opcode);
		for (let operand in operands)
			inst.Add(operand);
		mOut.EmitInstruction(inst);
	}

	static MCOperand Reg(MCRegister register) => .CreateReg(register);
	static MCOperand Imm(int64 value) => .CreateImm(value);
	static MCOperand Expr(MCExpr expr) => .CreateExpr(expr);

	/// symbol(%rip), reg
	void EmitRipLoad(uint16 opcode, MCRegister register, MCExpr address)
	{
		let inst = scope MCInst(opcode);
		inst.AddReg(register);
		// Two-address instructions have the register as a source, too.
		if (X86MCTargetDesc.InstrInfo.Get(opcode).GetTiedTo(1) == 0)
			inst.AddReg(register);
		inst..AddReg(X86.RIP)..AddImm(1)..AddReg(0)..AddExpr(address).AddReg(0);
		mOut.EmitInstruction(inst);
	}

	/// reg, symbol(%rip)
	void EmitRipStore(uint16 opcode, MCExpr address, MCRegister register) =>
		Emit(opcode, Reg(X86.RIP), Imm(1), Reg(0), Expr(address), Reg(0), Reg(register));

	void StartFunction(StringView name, MCSymbolAttr binding = .Global, bool hasCFI = true)
	{
		let symbol = Symbol(name);
		mOut.EmitCodeAlignment(16);
		if (binding != .Local)
			mOut.EmitSymbolAttribute(symbol, binding);
		mOut.EmitSymbolAttribute(symbol, .TypeFunction);
		mOut.EmitLabel(symbol);
		if (hasCFI)
			mOut.EmitCFIStartProc();
	}

	void EndFunction(StringView name, bool hasCFI = true)
	{
		if (hasCFI)
			mOut.EmitCFIEndProc();
		let end = mContext.CreateTempSymbol("func_end");
		mOut.EmitLabel(end);
		mOut.EmitELFSize(Symbol(name), Difference(end, Symbol(name)));
	}

	void PushFrame()
	{
		Emit(X86.PUSH64r, Reg(X86.RBP));
		mOut.EmitCFIDefCfaOffset(16);
		mOut.EmitCFIOffset(cRBP, -16);
		Emit(X86.MOV64rr, Reg(X86.RBP), Reg(X86.RSP));
		mOut.EmitCFIDefCfaRegister(cRBP);
	}

	void PopFrame()
	{
		Emit(X86.POP64r, Reg(X86.RBP));
		mOut.EmitCFIDefCfa(cRSP, 8);
		Emit(X86.RET64);
	}

	void EmitObject(StringView name, MCSection section, uint64 alignment, uint64 size)
	{
		let symbol = Symbol(name);
		mOut.EmitSymbolAttribute(symbol, .TypeObject);
		mOut.SwitchSection(section);
		mOut.EmitValueToAlignment(alignment);
		mOut.EmitLabel(symbol);
		mOut.EmitELFSize(symbol, Const((.)size));
	}

	/// A program that checks itself. It prints two lines and returns 0, or the number of the check that failed.
	void EmitProgram()
	{
		mOut.EmitFileDirective("program.c");
		mOut.SwitchSection(mSections.TextSection);

		/// Whether eax is what it should be.
		void Check(int number, int64 expected)
		{
			let good = mContext.CreateTempSymbol();
			if ((expected >= -128) && (expected < 128))
				Emit(X86.CMP32ri8, Reg(X86.EAX), Imm(expected));
			else
				Emit(X86.CMP32i32, Imm(expected));
			Emit(X86.JCC_1, Expr(Ref(good)), Imm(X86.COND_E));
			Emit(X86.MOV32ri, Reg(X86.EAX), Imm(number));
			Emit(X86.JMP_1, Expr(Ref(".Lreturn")));
			mOut.EmitLabel(good);
		}

		StartFunction("main");
		PushFrame();
		EmitRipLoad(X86.LEA64r, X86.RDI, Ref(".Lhello"));
		Emit(X86.CALL64pcrel32, Expr(Ref("puts", X86.S_PLT)));
		// The constructor has run.
		EmitRipLoad(X86.MOV32rm, X86.EAX, Ref("constructed"));
		Check(1, 7);
		// Initialized data with an address in it.
		EmitRipLoad(X86.MOV64rm, X86.RCX, Ref("pointer"));
		Emit(X86.MOV32rm, Reg(X86.EAX), Reg(X86.RCX), Imm(1), Reg(0), Imm(0), Reg(0));
		Check(2, 0x12345678);
		// Common, local common and zeroed variables.
		EmitRipLoad(X86.MOV64rm, X86.RCX, Ref("common_var", X86.S_GOTPCREL));
		Emit(X86.MOV32mi, Reg(X86.RCX), Imm(1), Reg(0), Imm(60), Reg(0), Imm(5));
		EmitRipLoad(X86.MOV32rm, X86.EAX, Plus(Ref("common_var"), 60));
		EmitRipLoad(X86.ADD32rm, X86.EAX, Ref("zeroed"));
		Check(3, 5);
		// Thread local variables, local exec and initial exec.
		Emit(X86.MOV32rm, Reg(X86.EAX), Reg(0), Imm(1), Reg(0), Expr(Ref("tls_data", X86.S_TPOFF)), Reg(X86.FS));
		EmitRipLoad(X86.MOV64rm, X86.RCX, Ref("tls_zero", X86.S_GOTTPOFF));
		Emit(X86.ADD32rm, Reg(X86.EAX), Reg(X86.EAX), Reg(X86.RCX), Imm(1), Reg(0), Imm(0), Reg(X86.FS));
		Check(4, 9);
		// A jump table, whose distances the assembler knows.
		Emit(X86.MOV32ri, Reg(X86.EDI), Imm(2));
		Emit(X86.CALL64pcrel32, Expr(Ref("select")));
		Check(5, 30);
		// A function in a section group, called through the GOT.
		Emit(X86.CALL64m, Reg(X86.RIP), Imm(1), Reg(0), Expr(Ref("inline_function", X86.S_GOTPCREL)), Reg(0));
		Check(6, 11);
		// An alias of a local function far away.
		Emit(X86.CALL64pcrel32, Expr(Ref("alias")));
		Check(7, 200);
		// An undefined weak symbol.
		EmitRipLoad(X86.MOV64rm, X86.RCX, Ref("missing", X86.S_GOTPCREL));
		Emit(X86.TEST64rr, Reg(X86.RCX), Reg(X86.RCX));
		Emit(X86.SETCCr, Reg(X86.CL), Imm(X86.COND_NE));
		Emit(X86.MOVZX32rr8, Reg(X86.EAX), Reg(X86.CL));
		Check(8, 0);
		// The unwinder finds the way through a frame.
		Emit(X86.CALL64pcrel32, Expr(Ref("unwind")));
		Check(9, 5);
		EmitRipLoad(X86.LEA64r, X86.RDI, Ref(".Lbye"));
		Emit(X86.CALL64pcrel32, Expr(Ref("puts", X86.S_PLT)));
		Emit(X86.XOR32rr, Reg(X86.EAX), Reg(X86.EAX), Reg(X86.EAX));
		mOut.EmitLabel(Symbol(".Lreturn"));
		PopFrame();
		EndFunction("main");
		mOut.EmitSymbolAttribute(Symbol("missing"), .Weak);

		// int unwind(): _Unwind_Backtrace stops when the callback has seen three frames.
		StartFunction("callback", .Local);
		Emit(X86.INC32m, Reg(X86.RSI), Imm(1), Reg(0), Imm(0), Reg(0));
		Emit(X86.XOR32rr, Reg(X86.EAX), Reg(X86.EAX), Reg(X86.EAX));
		Emit(X86.CMP32mi8, Reg(X86.RSI), Imm(1), Reg(0), Imm(0), Reg(0), Imm(5));
		Emit(X86.JCC_1, Expr(Ref(".Lcallback_end")), Imm(X86.COND_NE));
		Emit(X86.MOV32ri, Reg(X86.EAX), Imm(4));
		mOut.EmitLabel(Symbol(".Lcallback_end"));
		Emit(X86.RET64);
		EndFunction("callback");
		StartFunction("unwind", .Local);
		Emit(X86.PUSH64r, Reg(X86.RBX));
		mOut.EmitCFIAdjustCfaOffset(8);
		mOut.EmitCFIRelOffset(cRBX, 0);
		Emit(X86.SUB64ri8, Reg(X86.RSP), Reg(X86.RSP), Imm(16));
		mOut.EmitCFIAdjustCfaOffset(16);
		Emit(X86.MOV32mi, Reg(X86.RSP), Imm(1), Reg(0), Imm(12), Reg(0), Imm(0));
		EmitRipLoad(X86.LEA64r, X86.RDI, Ref("callback"));
		Emit(X86.LEA64r, Reg(X86.RSI), Reg(X86.RSP), Imm(1), Reg(0), Imm(12), Reg(0));
		Emit(X86.CALL64pcrel32, Expr(Ref("_Unwind_Backtrace", X86.S_PLT)));
		Emit(X86.MOV32rm, Reg(X86.EAX), Reg(X86.RSP), Imm(1), Reg(0), Imm(12), Reg(0));
		Emit(X86.ADD64ri8, Reg(X86.RSP), Reg(X86.RSP), Imm(16));
		mOut.EmitCFIAdjustCfaOffset(-16);
		Emit(X86.POP64r, Reg(X86.RBX));
		mOut.EmitCFIAdjustCfaOffset(-8);
		mOut.EmitCFIRestore(cRBX);
		Emit(X86.RET64);
		EndFunction("unwind");

		// int select(int n): 10 * (n + 1), through a jump table.
		StartFunction("select", .Local);
		EmitRipLoad(X86.LEA64r, X86.RCX, Ref(".Ltable"));
		Emit(X86.MOVSX64rm32, Reg(X86.RAX), Reg(X86.RCX), Imm(4), Reg(X86.RDI), Imm(0), Reg(0));
		Emit(X86.ADD64rr, Reg(X86.RAX), Reg(X86.RAX), Reg(X86.RCX));
		Emit(X86.JMP64r, Reg(X86.RAX));
		for (int i < 4)
		{
			mOut.EmitLabel(Symbol(scope $".Lcase{i}"));
			Emit(X86.MOV32ri, Reg(X86.EAX), Imm(10 * (i + 1)));
			Emit(X86.JMP_1, Expr(Ref(".Lselected")));
		}
		mOut.EmitLabel(Symbol(".Lselected"));
		Emit(X86.RET64);
		EndFunction("select");

		// Both directions need long branches.
		StartFunction("far", .Local);
		Emit(X86.XOR32rr, Reg(X86.EAX), Reg(X86.EAX), Reg(X86.EAX));
		mOut.EmitLabel(Symbol(".Lloop"));
		for (int i < 50)
			Emit(X86.ADD32ri8, Reg(X86.EAX), Reg(X86.EAX), Imm(1));
		Emit(X86.CMP32i32, Imm(200));
		Emit(X86.JCC_1, Expr(Ref(".Lloop")), Imm(X86.COND_L));
		Emit(X86.JMP_1, Expr(Ref(".Lfar_end")));
		mOut.EmitFill(200, 0xCC);
		mOut.EmitLabel(Symbol(".Lfar_end"));
		Emit(X86.RET64);
		EndFunction("far");
		mOut.EmitAssignment(Symbol("alias"), Ref("far"));

		StartFunction("constructor", .Local);
		EmitRipLoad(X86.MOV32rm, X86.EAX, Ref("constructed"));
		Emit(X86.ADD32ri8, Reg(X86.EAX), Reg(X86.EAX), Imm(4));
		EmitRipStore(X86.MOV32mr, Ref("constructed"), X86.EAX);
		Emit(X86.RET64);
		EndFunction("constructor");

		mOut.SwitchSection(mContext.GetELFSection(".text.inline_function", ELF.SHT_PROGBITS, ELF.SHF_ALLOC | ELF.SHF_EXECINSTR, 0,
			"inline_function", true));
		StartFunction("inline_function", .Weak);
		EmitRipLoad(X86.MOV32rm, X86.EAX, Ref("inline_data"));
		Emit(X86.RET64);
		EndFunction("inline_function");
		mOut.SwitchSection(mContext.GetELFSection(".data.inline_function", ELF.SHT_PROGBITS, ELF.SHF_ALLOC | ELF.SHF_WRITE, 0,
			"inline_function", true));
		mOut.EmitLabel(Symbol("inline_data"));
		mOut.EmitInt32(11);

		mOut.SwitchSection(mSections.InitArraySection);
		mOut.EmitValueToAlignment(8);
		mOut.EmitSymbolValue(Symbol("constructor"), 8);

		mOut.SwitchSection(mSections.ReadOnlySection);
		mOut.EmitValueToAlignment(4);
		mOut.EmitLabel(Symbol(".Ltable"));
		for (int i < 4)
			mOut.EmitAbsoluteSymbolDiff(Symbol(scope $".Lcase{i}"), Symbol(".Ltable"), 4);
		mOut.SwitchSection(mSections.GetMergeableStringSection(1, 1));
		mOut.EmitLabel(Symbol(".Lhello"));
		mOut.EmitBytes("hello from \"beef\"\t\\o/\0");
		mOut.EmitLabel(Symbol(".Lbye"));
		mOut.EmitBytes("bye\0");

		mOut.EmitSymbolAttribute(Symbol("constructed"), .Global);
		EmitObject("constructed", mSections.DataSection, 4, 4);
		mOut.EmitInt32(3);
		EmitObject("value", mSections.DataSection, 4, 8);
		mOut.EmitInt32(0);
		mOut.EmitInt32(0x12345678);
		EmitObject("pointer", mSections.DataSection, 8, 8);
		mOut.EmitValue(Plus(Ref("value"), 4), 8);
		EmitObject("zeroed", mSections.BSSSection, 32, 100);
		mOut.EmitZeros(100);
		EmitObject("tls_data", mSections.TLSDataSection, 4, 4);
		mOut.EmitInt32(9);
		mOut.EmitSymbolAttribute(Symbol("tls_zero"), .Global);
		EmitObject("tls_zero", mSections.TLSBSSSection, 4, 4);
		mOut.EmitZeros(4);
		mOut.EmitSymbolAttribute(Symbol("common_var"), .TypeObject);
		mOut.EmitCommonSymbol(Symbol("common_var"), 64, 16);
		mOut.EmitIdent("beef-llvm");
		mOut.SwitchSection(mSections.StackSection);
	}

	/// Everything else the object writer knows, without a meaning.
	void EmitVarious()
	{
		mOut.EmitFileDirective("various.c");
		mOut.SwitchSection(mSections.TextSection);
		StartFunction("relocations");
		PushFrame();
		// Every kind of reference.
		Emit(X86.MOV32ri, Reg(X86.EAX), Expr(Ref("external")));
		Emit(X86.MOV64ri32, Reg(X86.RAX), Expr(Ref("external")));
		Emit(X86.MOV64ri, Reg(X86.RAX), Expr(Plus(Ref("external"), -5)));
		Emit(X86.ADD64ri8, Reg(X86.RAX), Reg(X86.RAX), Expr(Ref("external")));
		Emit(X86.ADD64ri8, Reg(X86.RAX), Reg(X86.RAX), Expr(Difference(Symbol(".Lnear"), Symbol("relocations"))));
		Emit(X86.PUSH64i8, Expr(Difference(Symbol(".Lfar"), Symbol("relocations"))));
		Emit(X86.CMP32mi8, Reg(X86.RIP), Imm(1), Reg(0), Expr(Ref("external")), Reg(0), Expr(Ref("external")));
		Emit(X86.CMP8ri, Reg(X86.CL), Expr(Ref("external", X86.S_ABS8)));
		EmitRipLoad(X86.MOV64rm, X86.RAX, Ref("external", X86.S_GOTPCREL));
		EmitRipLoad(X86.MOV32rm, X86.EAX, Ref("external", X86.S_GOTPCREL));
		EmitRipLoad(X86.ADD64rm, X86.R9, Ref("external", X86.S_GOTPCREL_NORELAX));
		EmitRipLoad(X86.MOV64rm, X86.R17, Ref("external", X86.S_GOTPCREL));
		EmitRipLoad(X86.LEA64r, X86.R15, Ref("_GLOBAL_OFFSET_TABLE_"));
		EmitRipLoad(X86.LEA64r, X86.RDI, Ref("tls_external", X86.S_TLSGD));
		EmitRipLoad(X86.LEA64r, X86.RDI, Ref("tls_external", X86.S_TLSLD));
		EmitRipLoad(X86.LEA64r, X86.RAX, Ref("tls_external", X86.S_TLSDESC));
		EmitRipLoad(X86.MOV64rm, X86.RAX, Ref("tls_external2", X86.S_GOTTPOFF));
		Emit(X86.LEA64r, Reg(X86.RAX), Reg(X86.RAX), Imm(1), Reg(0), Expr(Ref("tls_external", X86.S_DTPOFF)), Reg(0));
		Emit(X86.MOV64ri, Reg(X86.RCX), Expr(Ref("external", X86.S_GOTOFF)));
		Emit(X86.MOV64ri, Reg(X86.RCX), Expr(Ref("external", X86.S_GOT)));
		Emit(X86.MOV64ri, Reg(X86.RCX), Expr(Ref("external", X86.S_PLTOFF)));
		Emit(X86.MOV32ri, Reg(X86.ECX), Expr(Ref("external", X86.S_SIZE)));
		Emit(X86.CALL64pcrel32, Expr(Ref("external")));
		Emit(X86.CALL64pcrel32, Expr(Ref("relocations")));
		Emit(X86.CALL64pcrel32, Expr(Ref("local_function")));
		Emit(X86.CALL64pcrel32, Expr(Ref("local_function", X86.S_PLT)));
		Emit(X86.CALL64pcrel32, Expr(Ref("resolver")));
		Emit(X86.JMP_1, Expr(Ref("external")));
		Emit(X86.JMP_1, Expr(Ref("hidden_function")));
		Emit(X86.JCC_1, Expr(Ref("weak_function")), Imm(X86.COND_NE));
		Emit(X86.JMP_1, Expr(Ref("weak_reference")));
		EmitRipLoad(X86.MOVAPSrm, X86.XMM1, Ref(".Lconstant"));
		EmitRipLoad(X86.MOVAPSrm, X86.XMM1, Plus(Ref(".Lconstant"), 8));
		mOut.EmitLabel(Symbol(".Lnear"));
		PopFrame();
		mOut.EmitCodeAlignment(16, 5);
		mOut.EmitCodeAlignment(64);
		mOut.EmitLabel(Symbol(".Lfar"));
		EndFunction("relocations");
		mOut.EmitWeakReference(Symbol("weak_reference"), Symbol("weak_target"));

		StartFunction("local_function", .Local);
		mOut.EmitCFIPersonality(Symbol("DW.ref.__gxx_personality_v0"), cPersonalityEncoding);
		mOut.EmitCFILsda(Symbol(".Lexception"), cPCRel4);
		Emit(X86.NOOP);
		mOut.EmitCFIRememberState();
		mOut.EmitCFIDefCfaOffset(1000);
		mOut.EmitFill(300, 0x90);
		mOut.EmitCFIRestoreState();
		Emit(X86.NOOP);
		mOut.EmitCFISameValue(cRBX);
		mOut.EmitCFIUndefined(cRIP);
		mOut.EmitCFIRegister(cRBX, cRAX);
		mOut.EmitFill(70000, 0x90);
		mOut.EmitCFIValOffset(cRSP, 16);
		mOut.EmitCFIGnuArgsSize(32);
		mOut.EmitCFIOffset(cRBX, 24);
		uint8[?] escape = .(0x0F, 3, 0x77, 8, 6);
		mOut.EmitCFIEscape(escape);
		Emit(X86.RET64);
		EndFunction("local_function");

		mOut.EmitSymbolAttribute(Symbol("hidden_function"), .Hidden);
		StartFunction("hidden_function");
		mOut.EmitCFISignalFrame();
		Emit(X86.RET64);
		EndFunction("hidden_function");
		StartFunction("weak_function", .Weak);
		mOut.EmitCFIReturnColumn(cRAX);
		Emit(X86.RET64);
		EndFunction("weak_function");
		mOut.EmitCodeAlignment(16);
		mOut.EmitSymbolAttribute(Symbol("resolver"), .Global);
		mOut.EmitSymbolAttribute(Symbol("resolver"), .TypeIndFunction);
		mOut.EmitLabel(Symbol("resolver"));
		mOut.EmitCFIStartProc(true);
		mOut.EmitCFIDefCfa(cRSP, 8);
		Emit(X86.RET64);
		mOut.EmitCFIEndProc();

		mOut.SwitchSection(mSections.LSDASection);
		mOut.EmitLabel(Symbol(".Lexception"));
		mOut.EmitInt8(255);
		mOut.EmitULEB128Value(Difference(Symbol(".Lexception_end"), Symbol(".Lexception_start")));
		mOut.EmitLabel(Symbol(".Lexception_start"));
		mOut.EmitULEB128Value(Difference(Symbol(".Lfar"), Symbol("relocations")));
		mOut.EmitSLEB128Value(Difference(Symbol("relocations"), Symbol(".Lfar")));
		mOut.EmitULEB128IntValue(300);
		mOut.EmitSLEB128IntValue(-300);
		mOut.EmitZeros(130);
		mOut.EmitLabel(Symbol(".Lexception_end"));

		mOut.SwitchSection(mSections.GetMergeableConstSection(16));
		mOut.EmitValueToAlignment(16);
		mOut.EmitLabel(Symbol(".Lconstant"));
		mOut.EmitInt64(1);
		mOut.EmitInt64(0xFEDCBA9876543210);

		mOut.SwitchSection(mSections.DataRelROSection);
		mOut.EmitLabel(Symbol("table"));
		for (let name in StringView[?]("external", "local_function", "hidden_function", ".Lconstant", "resolver", "table", "protected_data"))
			mOut.EmitSymbolValue(Symbol(name), 8);
		mOut.EmitValue(Ref("external"), 4);
		mOut.EmitValue(Ref("external"), 2);
		mOut.EmitValue(Ref("external"), 1);
		mOut.EmitInt8(1);
		mOut.EmitAbsoluteSymbolDiff(Symbol("external"), Symbol("table"), 4);
		mOut.EmitAbsoluteSymbolDiff(Symbol("external"), Symbol("table"), 8);
		mOut.EmitValue(MCUnaryExpr.Create(.Not, Difference(Symbol(".Lfar"), Symbol("relocations")), mContext), 8);
		mOut.EmitValue(MCBinaryExpr.Create(.Mul, Const(3), Difference(Symbol(".Lexception_end"), Symbol(".Lexception")), mContext), 4);
		mOut.EmitFill(Const(3), 2, 0x1234);
		mOut.EmitFill(Difference(Symbol(".Lexception_end"), Symbol(".Lexception")), 1, 7);
		mOut.EmitValueToAlignment(32, 0x55);
		mOut.EmitValueToAlignment(64, 0x1234, 2);
		mOut.EmitValueToOffset(Const(600), 0x11);
		mOut.EmitIntValue(0x112233, 3);

		mOut.SwitchSection(mSections.DataSection);
		mOut.EmitSymbolAttribute(Symbol("protected_data"), .Global);
		mOut.EmitSymbolAttribute(Symbol("protected_data"), .Protected);
		mOut.EmitLabel(Symbol("protected_data"));
		mOut.EmitBytes("no terminator\r\u{1}\n9");
		mOut.EmitSymbolAttribute(Symbol("internal_data"), .Global);
		mOut.EmitSymbolAttribute(Symbol("internal_data"), .Internal);
		mOut.EmitLabel(Symbol("internal_data"));
		mOut.EmitInt16(0xFFFF);
		mOut.EmitSymbolAttribute(Symbol("unique_data"), .TypeGnuUniqueObject);
		mOut.EmitLabel(Symbol("unique_data"));
		mOut.EmitInt64(uint64.MaxValue);
		// Names that need quotes, and aliases.
		mOut.EmitLabel(Symbol("a name with \"quotes\" and spaces"));
		mOut.EmitSymbolValue(Symbol("a name with \"quotes\" and spaces"), 8);
		mOut.EmitAssignment(Symbol("inner_alias"), Plus(Ref("protected_data"), 2));
		mOut.EmitSymbolAttribute(Symbol("inner_alias"), .Global);
		mOut.EmitAssignment(Symbol("function_alias"), Ref("relocations"));
		mOut.EmitSymbolAttribute(Symbol("function_alias"), .Weak);
		mOut.EmitAssignment(Symbol("absolute"), Const(0x1234));
		mOut.EmitSymbolAttribute(Symbol("absolute"), .Global);
		mOut.EmitSymbolValue(Symbol("inner_alias"), 8);
		mOut.EmitSymbolValue(Symbol("absolute"), 8);
		mOut.EmitLocalCommonSymbol(Symbol("local_common"), 24, 8);
		mOut.EmitCommonSymbol(Symbol("common"), 128, 32);
		mOut.EmitSymbolValue(Symbol("local_common"), 8);
		mOut.EmitSymbolValue(Symbol("common"), 8);

		// Section groups, with and without comdat, sections of equal names, and special flags.
		let data = ELF.SHF_ALLOC | ELF.SHF_WRITE;
		mOut.SwitchSection(mContext.GetELFSection(".data.group", ELF.SHT_PROGBITS, data, 0, "undefined_signature", true));
		mOut.EmitSymbolValue(Symbol("table"), 8);
		mOut.SwitchSection(mContext.GetELFSection(".bss.group", ELF.SHT_NOBITS, data, 0, "undefined_signature", true));
		mOut.EmitZeros(17);
		mOut.SwitchSection(mContext.GetELFSection(".data.group", ELF.SHT_PROGBITS, data, 0, "table", false));
		mOut.EmitInt32(1);
		for (uint32 id = 1; id <= 3; id++)
		{
			mOut.SwitchSection(mContext.GetELFSection(".rodata.same", ELF.SHT_PROGBITS, ELF.SHF_ALLOC, 0, "", false, id));
			mOut.EmitInt32(id);
			mOut.EmitSymbolValue(Symbol("table"), 8);
		}
		mOut.SwitchSection(mContext.GetELFSection("kept", ELF.SHT_PROGBITS, data | ELF.SHF_GNU_RETAIN));
		mOut.EmitInt8(1);
		mOut.SwitchSection(mContext.GetELFSection("with space", ELF.SHT_NOTE, 0));
		mOut.EmitInt8(1);
		mOut.PushSection();
		mOut.SwitchSection(mContext.GetELFSection("linked", ELF.SHT_PROGBITS, ELF.SHF_ALLOC | ELF.SHF_LINK_ORDER, 0, "", false,
			MCSection.cNonUniqueID, Symbol("relocations")));
		mOut.EmitSymbolValue(Symbol("relocations"), 8);
		mOut.PopSection();
		mOut.EmitInt8(2);
		mOut.SwitchSection(mContext.GetELFSection(".ldata", ELF.SHT_PROGBITS, data | ELF.SHF_X86_64_LARGE));
		mOut.EmitInt8(3);
		mOut.SwitchSection(mSections.GetMergeableStringSection(4, 4));
		mOut.EmitInt64(0x41);
		mOut.EmitIdent("first");
		mOut.EmitIdent("second");
		mOut.EmitFileDirective("second.c");
		mOut.SwitchSection(mSections.StackSection);
	}

	/// Branches, alignments and label distances that depend on each other.
	void EmitRandom(Random rand)
	{
		const int cLabels = 60;
		mOut.EmitFileDirective("random.c");
		MCSymbol[cLabels] labels = ?;
		for (int i < cLabels)
			labels[i] = Symbol(scope $".Llabel{i}");
		MCSymbol Label() => labels[rand.Next(cLabels)];
		MCSymbol NearbyLabel(int i) => labels[Math.Clamp(i + rand.Next(-4, 5), 0, cLabels - 1)];

		mOut.SwitchSection(mSections.TextSection);
		mOut.EmitCFIStartProc();
		for (int i < cLabels)
		{
			for (int count = rand.Next(12); count > 0; count--)
			{
				switch (rand.Next(12))
				{
				case 0, 1, 2: Emit(X86.JCC_1, Expr(Ref(NearbyLabel(i))), Imm(rand.Next(16)));
				case 3, 4: Emit(X86.JMP_1, Expr(Ref(NearbyLabel(i))));
				case 5: Emit(X86.CALL64pcrel32, Expr(Ref(Label())));
				case 6: Emit(X86.ADD32ri8, Reg(X86.R9D), Reg(X86.R9D), Expr(Difference(NearbyLabel(i), labels[i])));
				case 7: Emit(X86.PUSH64i8, Expr(Difference(Label(), Label())));
				case 8: Emit(X86.MOV64rr, Reg(X86.RAX), Reg(X86.R12));
				case 9: mOut.EmitFill((uint64)rand.Next(40), 0x90);
				case 10:
					let alignment = 1 << rand.Next(1, 6);
					mOut.EmitCodeAlignment((uint64)alignment, (rand.Next(2) == 0) ? 0 : (uint64)rand.Next(1, (int32)alignment));
				case 11: mOut.EmitCFIDefCfaOffset(8 * rand.Next(1, 100));
				}
			}
			mOut.EmitLabel(labels[i]);
		}
		Emit(X86.RET64);
		mOut.EmitCFIEndProc();
		mOut.SwitchSection(mSections.ReadOnlySection);
		for (int i < 40)
		{
			switch (rand.Next(4))
			{
			case 0: mOut.EmitULEB128Value(Difference(labels[cLabels - 1 - i / 2], labels[i / 2]));
			case 1: mOut.EmitSLEB128Value(Difference(Label(), Label()));
			case 2: mOut.EmitAbsoluteSymbolDiff(Label(), Label(), 4);
			case 3: mOut.EmitFill(Difference(labels[i + 1], labels[i]), 1, i);
			}
		}
		mOut.SwitchSection(mSections.StackSection);
	}

	/// Input that no object file can represent.
	void EmitMistake(int32 number)
	{
		mOut.SwitchSection(mSections.TextSection);
		mOut.EmitLabel(Symbol("start"));
		mOut.SwitchSection(mSections.ReadOnlySection);
		mOut.EmitLabel(Symbol("constants"));
		mOut.EmitInt32(0);
		mOut.SwitchSection(mSections.DataSection);
		mOut.EmitLabel(Symbol("data"));
		switch (number)
		{
		case 1: mOut.EmitLabel(Symbol("start"));
		case 2: Emit(X86.JMP_4, Expr(Ref(".Lnowhere")));
		case 3: Emit(X86.CALL64pcrel32, Expr(Ref("external", X86.S_DTPOFF)));
		case 4: mOut.EmitValue(MCBinaryExpr.Create(.Mul, Const(3), Ref("data"), mContext), 8);
		case 5: mOut.EmitAbsoluteSymbolDiff(Symbol("start"), Symbol("constants"), 8);
		case 6: mOut.EmitULEB128Value(Ref("external"));
		case 7: mOut.EmitFill(Ref("external"), 1, 0);
		case 8: mOut.EmitAbsoluteSymbolDiff(Symbol("data"), Symbol("external"), 8);
		case 9:
			mOut.SwitchSection(mSections.BSSSection);
			mOut.EmitInt8(1);
		default: Runtime.FatalError(scope $"there is no mistake {number}");
		}
	}

	static bool Build(StringView kind, int32 seed, MCContext context, MCStreamer streamer)
	{
		let sample = scope ObjectSample(context, streamer);
		streamer.InitSections();
		switch (kind)
		{
		case "program": sample.EmitProgram();
		case "various": sample.EmitVarious();
		case "mistake": sample.EmitMistake(seed);
		case "random": sample.EmitRandom(scope Random(seed));
		default:
			Console.Error.WriteLine($"unknown object: {kind}");
			return false;
		}
		streamer.Finish();
		for (let error in context.Errors)
			Console.Error.WriteLine($"error: {error}");
		return !context.HadError;
	}

	/// Writes an object once as assembly text and once assembled.
	public static bool Run(StringView kind, int32 seed, StringView asmPath, StringView objectPath)
	{
		let text = scope String();
		{
			let context = X86MCTargetDesc.CreateContext();
			defer delete context;
			let streamer = X86MCTargetDesc.CreateAsmStreamer(context, text);
			defer delete streamer;
			if (!Build(kind, seed, context, streamer))
				return false;
		}
		let bytes = scope List<uint8>();
		{
			let context = X86MCTargetDesc.CreateContext();
			defer delete context;
			let streamer = X86MCTargetDesc.CreateObjectStreamer(context, bytes);
			defer delete streamer;
			if (!Build(kind, seed, context, streamer))
				return false;
		}
		return (System.IO.File.WriteAllText(asmPath, text) case .Ok) && (System.IO.File.WriteAll(objectPath, bytes) case .Ok);
	}
}
