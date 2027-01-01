// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/Target/X86/X86FastISel.cpp: addresses, loads, stores and constants, and X86AddressMode of X86InstrBuilder.h
using System;
using System.Collections;
using BeefLLVM.Analysis;
using BeefLLVM.CodeGen;
using BeefLLVM.IR;
using BeefLLVM.MC;
using BeefLLVM.Support;

namespace BeefLLVM.Target;

/// base + scale * index + displacement + global value, where the base is a register or a stack slot.
struct X86AddressMode
{
	public bool mIsFrameBase;
	public Register mBase;
	public int mFrameIndex;
	public int mScale = 1;
	public Register mIndex;
	public int64 mDisp;
	public GlobalValue mGlobal;
	public uint16 mGlobalFlags;
	/// The displacement is the number of an entry of the constant pool.
	public bool mIsConstantPool;

	public this()
	{
		this = default;
		mScale = 1;
	}

	MachineOperand Displacement => (mGlobal != null) ? .Global(mGlobal, mDisp, mGlobalFlags) : mIsConstantPool ? .ConstantPool((.)mDisp, 0, mGlobalFlags) : .Imm(mDisp);

	/// Adds the five operands to an instruction.
	public void AddTo(MachineInstr inst)
	{
		inst.Add(mIsFrameBase ? MachineOperand.Frame(mFrameIndex) : MachineOperand.Use(mBase)).Imm(mScale).Use(mIndex);
		inst.Add(Displacement).Use(.None);
	}

	public void GetOperands(List<MachineOperand> operands)
	{
		operands.Add(mIsFrameBase ? MachineOperand.Frame(mFrameIndex) : MachineOperand.Use(mBase));
		operands.Add(.Imm(mScale));
		operands.Add(.Use(mIndex));
		operands.Add(Displacement);
		operands.Add(.Use(.None));
	}
}

/// Selects x86 instructions quickly. What it does not handle goes to the graph, so that only common code has to be known here.
class X86FastISel : FastISel
{
	/// One way to select a node. The first one whose result and predicate fit is taken.
	class Pattern
	{
		public MVT mResult;
		/// Or -1.
		public int mPredicate;
		/// For a truncation that only takes a part of the register.
		public int mSubReg;
		public int mOpcode;
		public int mRegClass;
		/// Operands that a fixed register gets first.
		public List<(MCRegister register, int operand)> mCopies = new .() ~ delete _;
		/// The operands of the node that the instruction has.
		public List<int> mOperands = new .() ~ delete _;
	}

	/// See scripts/gen/x86_fast_isel.py.
	const String cTable = Compiler.ReadText("data/x86-fast-isel.txt");
	/// The patterns for a form (the kinds of the operands), an opcode of ISD and the type of the first operand.
	static Dictionary<String, List<Pattern>> sPatterns ~ { if (_ != null) { for (let entry in _) { delete entry.key; DeleteContainerAndItems!(entry.value); } delete _; } };

	readonly X86Subtarget mSubtarget;
	bool[cPredicates] mPredicates;
	readonly bool mOptForSize;

	public this(FunctionLoweringInfo funcInfo, TargetLibraryInfo libInfo, X86Subtarget subtarget) : base(funcInfo, libInfo)
	{
		mSubtarget = subtarget;
		mOptForSize = mMF.mSource.HasOptSize;
		if (sPatterns == null)
			LoadPatterns();
		ComputePredicates();
	}

	bool ImportCallOptimization => mMF.mSource.mModule.GetModuleFlag("import-call-optimization") != null;

	static int Number(StringView text) => int.Parse(text).Value;

	static void LoadPatterns()
	{
		sPatterns = new .();
		for (let line in StringView(cTable).Split('\n', .RemoveEmptyEntries))
		{
			var parts = line.Split(' ');
			let key = new String();
			for (int i < 3)
				key.Append(parts.GetNext().Value, " ");
			let patterns = new List<Pattern>();
			for (let part in parts)
			{
				var fields = part.Split(':');
				let pattern = new Pattern();
				patterns.Add(pattern);
				pattern.mResult = (MVT)Number(fields.GetNext().Value);
				let predicate = fields.GetNext().Value;
				pattern.mPredicate = (predicate == "-") ? -1 : Number(predicate);
				let opcode = fields.GetNext().Value;
				let regClass = fields.GetNext().Value;
				if (opcode.StartsWith('s'))
				{
					pattern.mSubReg = Number(opcode.Substring(1));
					continue;
				}
				pattern.mOpcode = Number(opcode);
				pattern.mRegClass = Number(regClass);
				for (let operand in fields.GetNext().Value.Split(','))
				{
					let position = operand.IndexOf('=');
					if (position >= 0)
						pattern.mCopies.Add(((.)Number(operand.Substring(0, position)), Number(operand.Substring(position + 1))));
					else if (!operand.IsEmpty)
						pattern.mOperands.Add(Number(operand));
				}
			}
			sPatterns[key] = patterns;
		}
	}

	/// Emits the first pattern that fits, if there is any.
	Register EmitPattern(StringView form, int32 opcode, MVT type, MVT resultType, Register op0, Register op1, uint64 imm)
	{
		let key = scope $"{form} {opcode} {type.Underlying} ";
		if (!sPatterns.TryGetValue(key, let patterns))
			return .None;
		for (let pattern in patterns)
		{
			if ((pattern.mResult != resultType) || ((pattern.mPredicate >= 0) && !mPredicates[pattern.mPredicate]))
				continue;
			if (pattern.mSubReg != 0)
				return FastEmitExtractSubReg(resultType, op0, pattern.mSubReg);
			for (let (register, operand) in pattern.mCopies)
				Build(TargetOpcode.COPY).Def(register).Use((operand == 0) ? op0 : op1);
			let registers = scope List<Register>();
			let immediates = scope List<uint64>();
			for (let operand in pattern.mOperands)
			{
				if (form[operand] == 'i')
					immediates.Add(imm);
				else
					registers.Add((operand == 0) ? op0 : op1);
			}
			return FastEmitInst(pattern.mOpcode, mTRI.GetRegClass(pattern.mRegClass), registers, immediates);
		}
		return .None;
	}

	protected override Register FastEmitR(MVT type, MVT resultType, int32 opcode, Register op0) => EmitPattern("r", opcode, type, resultType, op0, .None, 0);
	protected override Register FastEmitRR(MVT type, MVT resultType, int32 opcode, Register op0, Register op1) => EmitPattern("rr", opcode, type, resultType, op0, op1, 0);
	protected override Register FastEmitI(MVT type, MVT resultType, int32 opcode, uint64 imm) => EmitPattern("i", opcode, type, resultType, .None, .None, imm);

	protected override Register FastEmitRI(MVT type, MVT resultType, int32 opcode, Register op0, uint64 imm)
	{
		if ((type == MVT.i64) && MathExtras.IsIntN(32, (int64)imm))
		{
			let result = EmitPattern("riP", opcode, type, resultType, op0, .None, imm);
			if (result.IsValid)
				return result;
		}
		return EmitPattern("ri", opcode, type, resultType, op0, .None, imm);
	}

	// Helpers

	TargetRegisterClass GetClass(int id) => mTRI.GetRegClass(id);
	MVT PointerVT => mTLI.GetPointerTy(mDL);
	bool IsScalarFPTypeInSSEReg(MVT type) => ((type == MVT.f64) && mSubtarget.HasSSE2) || ((type == MVT.f32) && mSubtarget.HasSSE1) || (type == MVT.f16);

	/// Whether values of the type can be handled here. Those of the x87 stack cannot.
	bool IsTypeLegal(IRType irType, out MVT type, bool allowI1 = false)
	{
		type = MVT.Other;
		let realVT = mTLI.GetValueType(mDL, irType, true);
		if ((realVT == MVT.Other) || !realVT.IsSimple)
			return false;
		type = realVT.Simple;
		if (((type == MVT.f64) && !mSubtarget.HasSSE2) || ((type == MVT.f32) && !mSubtarget.HasSSE1) || (type == MVT.f80))
			return false;
		return (allowI1 && (type == MVT.i1)) || mTLI.IsTypeLegal(type);
	}

	/// Adds an address to an instruction. The index must not be the stack pointer.
	MachineInstr AddFullAddress(MachineInstr inst, ref X86AddressMode address)
	{
		address.mIndex = ConstrainOperandRegClass(inst.mDesc, address.mIndex, inst.NumOperands + X86.AddrIndexReg);
		address.AddTo(inst);
		return inst;
	}

	Register EmitCopy(TargetRegisterClass regClass, Register source)
	{
		let result = CreateResultReg(regClass);
		Build(TargetOpcode.COPY).Def(result).Use(source);
		return result;
	}

	Register EmitImplicitDef(TargetRegisterClass regClass)
	{
		let result = CreateResultReg(regClass);
		Build(TargetOpcode.IMPLICIT_DEF).Def(result);
		return result;
	}

	// Loads and stores

	bool EmitLoad(MVT memoryType, ref X86AddressMode address, MachineMemOperand memory, out Register result, uint64 alignment = 1)
	{
		result = default;
		let isNonTemporal = (memory != null) && memory.IsNonTemporal;
		// Stores clear the other bits.
		let type = (memoryType == MVT.i1) ? MVT.i8 : memoryType;
		int opcode;
		switch (type)
		{
		case MVT.i8: opcode = X86.MOV8rm;
		case MVT.i16: opcode = X86.MOV16rm;
		case MVT.i32: opcode = X86.MOV32rm;
		case MVT.i64: opcode = X86.MOV64rm;
		case MVT.f32: opcode = mSubtarget.HasAVX512 ? X86.VMOVSSZrm_alt : (mSubtarget.HasAVX ? X86.VMOVSSrm_alt : (mSubtarget.HasSSE1 ? X86.MOVSSrm_alt : X86.LD_Fp32m));
		case MVT.f64: opcode = mSubtarget.HasAVX512 ? X86.VMOVSDZrm_alt : (mSubtarget.HasAVX ? X86.VMOVSDrm_alt : (mSubtarget.HasSSE2 ? X86.MOVSDrm_alt : X86.LD_Fp64m));
		case MVT.f80:
			return false;
		case MVT.v4f32:
			if (isNonTemporal && (alignment >= 16) && mSubtarget.HasSSE41)
				opcode = mSubtarget.HasVLX ? X86.VMOVNTDQAZ128rm : (mSubtarget.HasAVX ? X86.VMOVNTDQArm : X86.MOVNTDQArm);
			else if (alignment >= 16)
				opcode = mSubtarget.HasVLX ? X86.VMOVAPSZ128rm : (mSubtarget.HasAVX ? X86.VMOVAPSrm : X86.MOVAPSrm);
			else
				opcode = mSubtarget.HasVLX ? X86.VMOVUPSZ128rm : (mSubtarget.HasAVX ? X86.VMOVUPSrm : X86.MOVUPSrm);
		case MVT.v2f64:
			if (isNonTemporal && (alignment >= 16) && mSubtarget.HasSSE41)
				opcode = mSubtarget.HasVLX ? X86.VMOVNTDQAZ128rm : (mSubtarget.HasAVX ? X86.VMOVNTDQArm : X86.MOVNTDQArm);
			else if (alignment >= 16)
				opcode = mSubtarget.HasVLX ? X86.VMOVAPDZ128rm : (mSubtarget.HasAVX ? X86.VMOVAPDrm : X86.MOVAPDrm);
			else
				opcode = mSubtarget.HasVLX ? X86.VMOVUPDZ128rm : (mSubtarget.HasAVX ? X86.VMOVUPDrm : X86.MOVUPDrm);
		case MVT.v4i32, MVT.v2i64, MVT.v8i16, MVT.v16i8:
			if (isNonTemporal && (alignment >= 16) && mSubtarget.HasSSE41)
				opcode = mSubtarget.HasVLX ? X86.VMOVNTDQAZ128rm : (mSubtarget.HasAVX ? X86.VMOVNTDQArm : X86.MOVNTDQArm);
			else if (alignment >= 16)
				opcode = mSubtarget.HasVLX ? X86.VMOVDQA64Z128rm : (mSubtarget.HasAVX ? X86.VMOVDQArm : X86.MOVDQArm);
			else
				opcode = mSubtarget.HasVLX ? X86.VMOVDQU64Z128rm : (mSubtarget.HasAVX ? X86.VMOVDQUrm : X86.MOVDQUrm);
		case MVT.v8f32:
			if (isNonTemporal && (alignment >= 32) && mSubtarget.HasAVX2)
				opcode = mSubtarget.HasVLX ? X86.VMOVNTDQAZ256rm : X86.VMOVNTDQAYrm;
			else if (isNonTemporal && (alignment >= 16))
				return false;
			else if (alignment >= 32)
				opcode = mSubtarget.HasVLX ? X86.VMOVAPSZ256rm : X86.VMOVAPSYrm;
			else
				opcode = mSubtarget.HasVLX ? X86.VMOVUPSZ256rm : X86.VMOVUPSYrm;
		case MVT.v4f64:
			if (isNonTemporal && (alignment >= 32) && mSubtarget.HasAVX2)
				opcode = mSubtarget.HasVLX ? X86.VMOVNTDQAZ256rm : X86.VMOVNTDQAYrm;
			else if (isNonTemporal && (alignment >= 16))
				return false;
			else if (alignment >= 32)
				opcode = mSubtarget.HasVLX ? X86.VMOVAPDZ256rm : X86.VMOVAPDYrm;
			else
				opcode = mSubtarget.HasVLX ? X86.VMOVUPDZ256rm : X86.VMOVUPDYrm;
		case MVT.v8i32, MVT.v4i64, MVT.v16i16, MVT.v32i8:
			if (isNonTemporal && (alignment >= 32) && mSubtarget.HasAVX2)
				opcode = mSubtarget.HasVLX ? X86.VMOVNTDQAZ256rm : X86.VMOVNTDQAYrm;
			else if (isNonTemporal && (alignment >= 16))
				return false;
			else if (alignment >= 32)
				opcode = mSubtarget.HasVLX ? X86.VMOVDQA64Z256rm : X86.VMOVDQAYrm;
			else
				opcode = mSubtarget.HasVLX ? X86.VMOVDQU64Z256rm : X86.VMOVDQUYrm;
		case MVT.v16f32:
			if (isNonTemporal && (alignment >= 64))
				opcode = X86.VMOVNTDQAZrm;
			else
				opcode = (alignment >= 64) ? X86.VMOVAPSZrm : X86.VMOVUPSZrm;
		case MVT.v8f64:
			if (isNonTemporal && (alignment >= 64))
				opcode = X86.VMOVNTDQAZrm;
			else
				opcode = (alignment >= 64) ? X86.VMOVAPDZrm : X86.VMOVUPDZrm;
		case MVT.v8i64, MVT.v16i32, MVT.v32i16, MVT.v64i8:
			if (isNonTemporal && (alignment >= 64))
				opcode = X86.VMOVNTDQAZrm;
			else
				opcode = (alignment >= 64) ? X86.VMOVDQA64Zrm : X86.VMOVDQU64Zrm;
		default: return false;
		}
		result = CreateResultReg(mTLI.GetRegClassFor(type));
		let inst = AddFullAddress(Build(opcode).Def(result), ref address);
		if (memory != null)
			inst.AddMemOperand(memory, mMF);
		return true;
	}

	bool EmitStore(MVT memoryType, Register source, ref X86AddressMode address, MachineMemOperand memory = null, bool aligned = false)
	{
		var type = memoryType;
		var value = source;
		let isNonTemporal = (memory != null) && memory.IsNonTemporal;
		if (type == MVT.i1)
		{
			let masked = CreateResultReg(GetClass(X86RegClass.GR8));
			Build(X86.AND8ri).Def(masked).Use(value).Imm(1);
			value = masked;
			type = MVT.i8;
		}
		int opcode;
		switch (type)
		{
		case MVT.i8: opcode = X86.MOV8mr;
		case MVT.i16: opcode = X86.MOV16mr;
		case MVT.i32: opcode = (isNonTemporal && mSubtarget.HasSSE2) ? X86.MOVNTImr : X86.MOV32mr;
		case MVT.i64: opcode = (isNonTemporal && mSubtarget.HasSSE2) ? X86.MOVNTI_64mr : X86.MOV64mr;
		case MVT.f32:
			if (mSubtarget.HasSSE1)
			{
				if (isNonTemporal && mSubtarget.HasSSE4A)
					opcode = X86.MOVNTSS;
				else
					opcode = mSubtarget.HasAVX512 ? X86.VMOVSSZmr : (mSubtarget.HasAVX ? X86.VMOVSSmr : X86.MOVSSmr);
			}
			else
				opcode = X86.ST_Fp32m;
		case MVT.f64:
			if (mSubtarget.HasSSE2)
			{
				if (isNonTemporal && mSubtarget.HasSSE4A)
					opcode = X86.MOVNTSD;
				else
					opcode = mSubtarget.HasAVX512 ? X86.VMOVSDZmr : (mSubtarget.HasAVX ? X86.VMOVSDmr : X86.MOVSDmr);
			}
			else
				opcode = X86.ST_Fp64m;
		case MVT.x86mmx: opcode = (isNonTemporal && mSubtarget.HasSSE1) ? X86.MMX_MOVNTQmr : X86.MMX_MOVQ64mr;
		case MVT.v4f32:
			if (aligned)
			{
				if (isNonTemporal)
					opcode = mSubtarget.HasVLX ? X86.VMOVNTPSZ128mr : (mSubtarget.HasAVX ? X86.VMOVNTPSmr : X86.MOVNTPSmr);
				else
					opcode = mSubtarget.HasVLX ? X86.VMOVAPSZ128mr : (mSubtarget.HasAVX ? X86.VMOVAPSmr : X86.MOVAPSmr);
			}
			else
				opcode = mSubtarget.HasVLX ? X86.VMOVUPSZ128mr : (mSubtarget.HasAVX ? X86.VMOVUPSmr : X86.MOVUPSmr);
		case MVT.v2f64:
			if (aligned)
			{
				if (isNonTemporal)
					opcode = mSubtarget.HasVLX ? X86.VMOVNTPDZ128mr : (mSubtarget.HasAVX ? X86.VMOVNTPDmr : X86.MOVNTPDmr);
				else
					opcode = mSubtarget.HasVLX ? X86.VMOVAPDZ128mr : (mSubtarget.HasAVX ? X86.VMOVAPDmr : X86.MOVAPDmr);
			}
			else
				opcode = mSubtarget.HasVLX ? X86.VMOVUPDZ128mr : (mSubtarget.HasAVX ? X86.VMOVUPDmr : X86.MOVUPDmr);
		case MVT.v4i32, MVT.v2i64, MVT.v8i16, MVT.v16i8:
			if (aligned)
			{
				if (isNonTemporal)
					opcode = mSubtarget.HasVLX ? X86.VMOVNTDQZ128mr : (mSubtarget.HasAVX ? X86.VMOVNTDQmr : X86.MOVNTDQmr);
				else
					opcode = mSubtarget.HasVLX ? X86.VMOVDQA64Z128mr : (mSubtarget.HasAVX ? X86.VMOVDQAmr : X86.MOVDQAmr);
			}
			else
				opcode = mSubtarget.HasVLX ? X86.VMOVDQU64Z128mr : (mSubtarget.HasAVX ? X86.VMOVDQUmr : X86.MOVDQUmr);
		case MVT.v8f32:
			if (aligned)
			{
				if (isNonTemporal)
					opcode = mSubtarget.HasVLX ? X86.VMOVNTPSZ256mr : X86.VMOVNTPSYmr;
				else
					opcode = mSubtarget.HasVLX ? X86.VMOVAPSZ256mr : X86.VMOVAPSYmr;
			}
			else
				opcode = mSubtarget.HasVLX ? X86.VMOVUPSZ256mr : X86.VMOVUPSYmr;
		case MVT.v4f64:
			if (aligned)
			{
				if (isNonTemporal)
					opcode = mSubtarget.HasVLX ? X86.VMOVNTPDZ256mr : X86.VMOVNTPDYmr;
				else
					opcode = mSubtarget.HasVLX ? X86.VMOVAPDZ256mr : X86.VMOVAPDYmr;
			}
			else
				opcode = mSubtarget.HasVLX ? X86.VMOVUPDZ256mr : X86.VMOVUPDYmr;
		case MVT.v8i32, MVT.v4i64, MVT.v16i16, MVT.v32i8:
			if (aligned)
			{
				if (isNonTemporal)
					opcode = mSubtarget.HasVLX ? X86.VMOVNTDQZ256mr : X86.VMOVNTDQYmr;
				else
					opcode = mSubtarget.HasVLX ? X86.VMOVDQA64Z256mr : X86.VMOVDQAYmr;
			}
			else
				opcode = mSubtarget.HasVLX ? X86.VMOVDQU64Z256mr : X86.VMOVDQUYmr;
		case MVT.v16f32:
			if (aligned)
				opcode = isNonTemporal ? X86.VMOVNTPSZmr : X86.VMOVAPSZmr;
			else
				opcode = X86.VMOVUPSZmr;
		case MVT.v8f64:
			if (aligned)
				opcode = isNonTemporal ? X86.VMOVNTPDZmr : X86.VMOVAPDZmr;
			else
				opcode = X86.VMOVUPDZmr;
		case MVT.v8i64, MVT.v16i32, MVT.v32i16, MVT.v64i8:
			if (aligned)
				opcode = isNonTemporal ? X86.VMOVNTDQZmr : X86.VMOVDQA64Zmr;
			else
				opcode = X86.VMOVDQU64Zmr;
		default: return false;
		}
		// Some of these take any vector for a scalar.
		let desc = mTII.Get(opcode);
		value = ConstrainOperandRegClass(desc, value, desc.NumOperands - 1);
		let inst = AddFullAddress(Build(opcode), ref address).Use(value);
		if (memory != null)
			inst.AddMemOperand(memory, mMF);
		return true;
	}

	bool EmitStore(MVT type, Value source, ref X86AddressMode address, MachineMemOperand memory = null, bool aligned = false)
	{
		let value = (source is ConstantPointerNull) ? Context.GetInt(mDL.GetIntPtrType(source.mType), 0) : source;
		// Many constants can be a part of the store.
		if (let constant = value as ConstantInt)
		{
			int opcode = 0;
			switch (type)
			{
			case MVT.i1, MVT.i8: opcode = X86.MOV8mi;
			case MVT.i16: opcode = X86.MOV16mi;
			case MVT.i32: opcode = X86.MOV32mi;
			case MVT.i64: opcode = MathExtras.IsIntN(32, constant.SExtValue) ? X86.MOV64mi32 : 0;
			default:
			}
			if (opcode != 0)
			{
				let inst = AddFullAddress(Build(opcode), ref address).Imm((type == MVT.i1) ? (int64)constant.ZExtValue : constant.SExtValue);
				if (memory != null)
					inst.AddMemOperand(memory, mMF);
				return true;
			}
		}
		let register = GetRegForValue(value);
		return register.IsValid && EmitStore(type, register, ref address, memory, aligned);
	}

	// Addresses

	bool HasSmallCodeModel => (mTM.mCodeModel == .Small) || (mTM.mCodeModel == .Medium);

	/// Adds a global value or the register of a value to the address.
	bool HandleConstantAddress(Value value, ref X86AddressMode address)
	{
		if (let global = value as GlobalValue)
		{
			if (!HasSmallCodeModel || mTM.IsLargeGlobalValue(global) || (global.mThreadLocal != default) || global.IsAbsoluteSymbolRef)
				return false;
			// Addresses relative to the instruction pointer have no other registers. If there are some already, the global gets a register.
			if (!mSubtarget.IsPICStyleRIPRel || (!address.mBase.IsValid && !address.mIndex.IsValid))
			{
				address.mGlobal = global;
				let flags = mSubtarget.ClassifyGlobalReference(global);
				if (X86II.IsGlobalRelativeToPICBase(flags))
					address.mBase = ((X86InstrInfo)mTII).GetGlobalBaseReg(mMF);
				if (!X86II.IsGlobalStubReference(flags))
				{
					if (mSubtarget.IsPICStyleRIPRel)
						address.mBase = Register(X86.RIP);
					address.mGlobalFlags = flags;
					return true;
				}
				// The address has to be loaded. That is done once for an instruction.
				Register loaded = default;
				if (mLocalValueMap.TryGetValue(value, let known) && known.IsValid)
					loaded = known;
				else
				{
					var stub = X86AddressMode();
					stub.mBase = address.mBase;
					stub.mGlobal = global;
					stub.mGlobalFlags = flags;
					let saved = EnterLocalValueArea();
					let is64Bit = PointerVT == MVT.i64;
					if (mSubtarget.IsPICStyleRIPRel || (flags == X86II.MO_GOTPCREL) || (flags == X86II.MO_GOTPCREL_NORELAX))
						stub.mBase = Register(X86.RIP);
					loaded = CreateResultReg(GetClass(is64Bit ? X86RegClass.GR64 : X86RegClass.GR32));
					AddFullAddress(Build(is64Bit ? X86.MOV64rm : X86.MOV32rm).Def(loaded), ref stub);
					LeaveLocalValueArea(saved);
					mLocalValueMap[value] = loaded;
				}
				address.mBase = loaded;
				address.mGlobal = null;
				return true;
			}
		}
		return AddRegister(ref address, scope => GetRegForValue, value);
	}

	/// Makes the register of a value the base or the index, if there is place for one.
	bool AddRegister(ref X86AddressMode address, delegate Register(Value value) get, Value value)
	{
		if ((address.mGlobal != null) && mSubtarget.IsPICStyleRIPRel)
			return false;
		if (!address.mBase.IsValid)
		{
			address.mBase = get(value);
			return address.mBase.IsValid;
		}
		if (!address.mIndex.IsValid)
		{
			address.mIndex = get(value);
			return address.mIndex.IsValid;
		}
		return false;
	}

	/// Adds the indices of a GEP to an address: constants, and one that can be scaled.
	bool FoldIndices(User gep, ref X86AddressMode address, out bool isDone)
	{
		isDone = true;
		var disp = address.mDisp;
		var indexReg = address.mIndex;
		var scale = address.mScale;
		let pointerVT = mTLI.GetValueType(mDL, gep.mType).Simple;
		isDone = false;
		for (var step = GepTypes.GepTypeBegin(gep); step != GepTypes.GepTypeEnd(gep); step++)
		{
			var index = step.Operand;
			if (step.IsStruct)
			{
				disp = disp &+ (int64)mDL.GetStructLayout(step.StructType).mOffsets[(int)((ConstantInt)index).ZExtValue];
				continue;
			}
			// The index is multiplied by this.
			let stride = (int64)step.GetSequentialElementStride(mDL).mSize;
			while (true)
			{
				if (let constant = index as ConstantInt)
				{
					disp = disp &+ constant.SExtValue &* stride;
					break;
				}
				if (CanFoldAddIntoGEP(gep, index))
				{
					disp = disp &+ ((ConstantInt)((User)index).GetOperand(1)).SExtValue &* stride;
					index = ((User)index).GetOperand(0);
					continue;
				}
				if (indexReg.IsValid || ((address.mGlobal != null) && mSubtarget.IsPICStyleRIPRel) || ((stride != 1) && (stride != 2) && (stride != 4) && (stride != 8)))
					return true;
				scale = (.)stride;
				indexReg = GetRegForGEPIndex(pointerVT, index);
				if (!indexReg.IsValid)
					return false;
				break;
			}
		}
		if (!MathExtras.IsIntN(32, disp))
			return true;
		address.mIndex = indexReg;
		address.mScale = scale;
		address.mDisp = disp;
		isDone = true;
		return true;
	}

	/// Tries to make a value a part of the address. If this returns false, the address may have changed.
	bool SelectAddress(Value start, ref X86AddressMode address)
	{
		var value = start;
		// The GEPs that are a part of the address already.
		let geps = scope List<Value>();
		var savedAddress = address;
		while (true)
		{
			User user = null;
			if (let inst = value as Instruction)
			{
				// Instructions of other blocks may have no registers yet.
				if (IsStaticAlloca(value) || (mFuncInfo.GetBlock(inst.mParent) == mFuncInfo.mBlock))
					user = inst;
			}
			else if (value is ConstantExpr)
				user = (User)value;
			// These are the segments.
			if (value.mType.IsPointer && (value.mType.AddressSpace > 255))
				return false;
			if (user == null)
				break;
			switch (OpcodeOf(user))
			{
			case .BitCast: return SelectAddress(user.GetOperand(0), ref address);
			case .IntToPtr:
				if (mTLI.GetValueType(mDL, ((Value)user.GetOperand(0)).mType) == PointerVT)
					return SelectAddress(user.GetOperand(0), ref address);
			case .PtrToInt:
				if (mTLI.GetValueType(mDL, user.mType) == PointerVT)
					return SelectAddress(user.GetOperand(0), ref address);
			case .Alloca:
				if (mFuncInfo.mStaticAllocaMap.TryGetValue((AllocaInst)user, let slot))
				{
					address.mIsFrameBase = true;
					address.mFrameIndex = slot;
					return true;
				}
			case .Add:
				if (let constant = user.GetOperand(1) as ConstantInt)
				{
					let disp = address.mDisp &+ constant.SExtValue;
					if (MathExtras.IsIntN(32, disp))
					{
						address.mDisp = disp;
						return SelectAddress(user.GetOperand(0), ref address);
					}
				}
			case .GetElementPtr:
				savedAddress = address;
				if (!FoldIndices(user, ref address, let isDone))
					return false;
				if (!isDone)
					break;
				geps.Add(value);
				let pointer = (Value)user.GetOperand(0);
				if ((pointer is Instruction) && (((Instruction)pointer).mOpcode == .GetElementPtr))
				{
					value = pointer;
					continue;
				}
				if (SelectAddress(pointer, ref address))
					return true;
				// The pointer did not fit, so the GEP becomes a register.
				address = savedAddress;
				for (int i = geps.Count - 1; i >= 0; i--)
				{
					if (HandleConstantAddress(geps[i], ref address))
						return true;
				}
				return false;
			default:
			}
			break;
		}
		return HandleConstantAddress(value, ref address);
	}

	/// The same for the target of a call.
	bool SelectCallAddress(Value value, ref X86AddressMode address)
	{
		User user = null;
		// Values of other blocks have registers only if FunctionLoweringInfo gave them some.
		bool isInBlock = true;
		if (let inst = value as Instruction)
		{
			user = inst;
			isInBlock = inst.mParent == mFuncInfo.mBlock.mSource;
		}
		else if (value is ConstantExpr)
			user = (User)value;
		if ((user != null) && isInBlock)
		{
			switch (OpcodeOf(user))
			{
			case .BitCast: return SelectCallAddress(user.GetOperand(0), ref address);
			case .IntToPtr:
				if (mTLI.GetValueType(mDL, ((Value)user.GetOperand(0)).mType) == PointerVT)
					return SelectCallAddress(user.GetOperand(0), ref address);
			case .PtrToInt:
				if (mTLI.GetValueType(mDL, user.mType) == PointerVT)
					return SelectCallAddress(user.GetOperand(0), ref address);
			default:
			}
		}
		if (let global = value as GlobalValue)
		{
			if (!HasSmallCodeModel || (mSubtarget.IsPICStyleRIPRel && (address.mBase.IsValid || address.mIndex.IsValid)) || ((global is GlobalVariable) && (global.mThreadLocal != default)))
				return false;
			address.mGlobal = global;
			// The call decides whether the address is loaded.
			if (mSubtarget.IsPICStyleRIPRel)
				address.mBase = Register(X86.RIP);
			else
				address.mGlobalFlags = mSubtarget.ClassifyLocalReference(null);
			return true;
		}

		Register GetCallReg(Value target)
		{
			let register = GetRegForValue(target);
			// Calls need 64 bits even if pointers have 32.
			if (!register.IsValid || !mSubtarget.IsTarget64BitILP32)
				return register;
			let copy = CreateResultReg(GetClass(X86RegClass.GR32));
			Build(X86.MOV32rr).Def(copy).Use(register);
			let extended = CreateResultReg(GetClass(X86RegClass.GR64));
			Build(TargetOpcode.SUBREG_TO_REG).Def(extended).Imm(0).Use(copy).Imm(X86.sub_32bit);
			return extended;
		}
		return AddRegister(ref address, scope => GetCallReg, value);
	}

	/// Folds the load into the instruction, which has the operands of the address then.
	protected override bool TryToFoldLoadIntoMI(MachineInstr inst, int operand, MemoryInst load)
	{
		var address = X86AddressMode();
		if (!SelectAddress(load.Pointer, ref address))
			return false;
		let operands = scope List<MachineOperand>();
		address.GetOperands(operands);
		let result = ((X86InstrInfo)mTII).FoldAddress(inst, operand, operands, (.)mDL.AllocSize(load.mType), load.mAlign);
		if (result == null)
			return false;
		// The index may be in the wrong class.
		for (int i < result.NumOperands)
		{
			if (!result[i].IsReg || result[i].IsDef || (result[i].Reg != address.mIndex))
				continue;
			let index = ConstrainOperandRegClass(result.mDesc, result[i].Reg, i);
			if (index != result[i].Reg)
				result[i].Reg = index;
		}
		if (inst.IsCall)
			mMF.MoveCallSite(inst, result);
		result.AddMemOperand(CreateMemOperandFor(load), mMF);
		result.CloneSymbols(inst);
		RemoveDeadCode(inst, inst.mNext);
		return true;
	}

	// Constants

	Register MaterializeInt(ConstantInt constant, MVT givenType)
	{
		if (givenType > MVT.i64)
			return .None;
		let imm = constant.ZExtValue;
		if (imm == 0)
		{
			let zero = FastEmitInst(X86.MOV32r0, GetClass(X86RegClass.GR32));
			switch (givenType)
			{
			case MVT.i1, MVT.i8: return FastEmitExtractSubReg(MVT.i8, zero, X86.sub_8bit);
			case MVT.i16: return FastEmitExtractSubReg(MVT.i16, zero, X86.sub_16bit);
			case MVT.i32: return zero;
			case MVT.i64:
				let result = CreateResultReg(GetClass(X86RegClass.GR64));
				Build(TargetOpcode.SUBREG_TO_REG).Def(result).Imm(0).Use(zero).Imm(X86.sub_32bit);
				return result;
			default: Runtime.FatalError("unexpected type of a constant");
			}
		}
		let type = (givenType == MVT.i1) ? MVT.i8 : givenType;
		int opcode;
		switch (type)
		{
		case MVT.i8: opcode = X86.MOV8ri;
		case MVT.i16: opcode = X86.MOV16ri;
		case MVT.i32: opcode = X86.MOV32ri;
		case MVT.i64: opcode = MathExtras.IsUIntN(32, imm) ? X86.MOV32ri64 : (MathExtras.IsIntN(32, (int64)imm) ? X86.MOV64ri32 : X86.MOV64ri);
		default: Runtime.FatalError("unexpected type of a constant");
		}
		return FastEmitInst(opcode, mTLI.GetRegClassFor(type), default, scope uint64[](imm));
	}

	Register MaterializeFP(ConstantFP constant, MVT type)
	{
		if (constant.IsNullValue)
			return FastMaterializeFloatZero(constant);
		if (!HasSmallCodeModel && (mTM.mCodeModel != .Large))
			return .None;
		int opcode;
		switch (type)
		{
		case MVT.f32: opcode = mSubtarget.HasAVX512 ? X86.VMOVSSZrm_alt : (mSubtarget.HasAVX ? X86.VMOVSSrm_alt : (mSubtarget.HasSSE1 ? X86.MOVSSrm_alt : X86.LD_Fp32m));
		case MVT.f64: opcode = mSubtarget.HasAVX512 ? X86.VMOVSDZrm_alt : (mSubtarget.HasAVX ? X86.VMOVSDrm_alt : (mSubtarget.HasSSE2 ? X86.MOVSDrm_alt : X86.LD_Fp64m));
		default: return .None;
		}
		let alignment = mDL.PreferredAlign(constant.mType);
		let isLarge = mTM.mCodeModel == .Large;
		let flags = mSubtarget.ClassifyLocalReference(null);
		Register picBase = default;
		if ((flags == X86II.MO_PIC_BASE_OFFSET) || (flags == X86II.MO_GOTOFF))
			picBase = ((X86InstrInfo)mTII).GetGlobalBaseReg(mMF);
		else if (mSubtarget.Is64Bit && !isLarge)
			picBase = Register(X86.RIP);
		let index = mMF.mConstantPool.GetIndex(constant, alignment);
		let result = CreateResultReg(mTLI.GetRegClassFor(type));
		if (mSubtarget.Is64Bit && isLarge)
		{
			let address = CreateResultReg(GetClass(X86RegClass.GR64));
			Build(X86.MOV64ri).Def(address).Add(.ConstantPool(index, 0, flags));
			Build(opcode).Def(result).Use(address).Imm(1).Use(picBase).Imm(0).Use(.None)
				.With(mMF.CreateMemOperand(.ConstantPool(mMF), .Load, .Scalar((.)mDL.PointerBits()), alignment), mMF);
			return result;
		}
		Build(opcode).Def(result).Use(picBase).Imm(1).Use(.None).Add(.ConstantPool(index, 0, flags)).Use(.None);
		return result;
	}

	int LeaOpcode => (PointerVT == MVT.i32) ? (mSubtarget.IsTarget64BitILP32 ? X86.LEA64_32r : X86.LEA32r) : X86.LEA64r;

	Register MaterializeGlobal(GlobalValue global, MVT type)
	{
		if (!HasSmallCodeModel || mTM.IsLargeGlobalValue(global))
			return .None;
		var address = X86AddressMode();
		if (!SelectAddress(global, ref address))
			return .None;
		if (!address.mIsFrameBase && !address.mIndex.IsValid && (address.mDisp == 0) && (address.mGlobal == null))
			return address.mBase;
		let result = CreateResultReg(mTLI.GetRegClassFor(type));
		// The address may need more than 32 bits.
		if ((mTM.mRelocModel == .Static) && (PointerVT == MVT.i64))
			Build(X86.MOV64ri).Def(result).Add(.Global(global));
		else
			AddFullAddress(Build(LeaOpcode).Def(result), ref address);
		return result;
	}

	protected override Register FastMaterializeConstant(Constant constant)
	{
		let realVT = mTLI.GetValueType(mDL, constant.mType, true);
		if (!realVT.IsSimple)
			return .None;
		let type = realVT.Simple;
		if (let number = constant as ConstantInt)
			return MaterializeInt(number, type);
		if (let number = constant as ConstantFP)
			return MaterializeFP(number, type);
		if (let global = constant as GlobalValue)
			return MaterializeGlobal(global, type);
		if (constant is UndefValue)
		{
			int opcode = 0;
			switch (type)
			{
			case MVT.f32: opcode = mSubtarget.HasSSE1 ? 0 : X86.LD_Fp032;
			case MVT.f64: opcode = mSubtarget.HasSSE2 ? 0 : X86.LD_Fp064;
			case MVT.f80: opcode = X86.LD_Fp080;
			default:
			}
			if (opcode != 0)
				return FastEmitInst(opcode, mTLI.GetRegClassFor(type));
		}
		return .None;
	}

	protected override Register FastMaterializeAlloca(AllocaInst alloca)
	{
		if (!mFuncInfo.mStaticAllocaMap.ContainsKey(alloca))
			return .None;
		var address = X86AddressMode();
		if (!SelectAddress(alloca, ref address))
			return .None;
		let result = CreateResultReg(mTLI.GetRegClassFor(PointerVT));
		AddFullAddress(Build(LeaOpcode).Def(result), ref address);
		return result;
	}

	protected override Register FastMaterializeFloatZero(ConstantFP constant)
	{
		if (!IsTypeLegal(constant.mType, let type))
			return .None;
		int opcode;
		switch (type)
		{
		case MVT.f16: opcode = mSubtarget.HasAVX512 ? X86.AVX512_FsFLD0SH : X86.FsFLD0SH;
		case MVT.f32: opcode = mSubtarget.HasAVX512 ? X86.AVX512_FsFLD0SS : (mSubtarget.HasSSE1 ? X86.FsFLD0SS : X86.LD_Fp032);
		case MVT.f64: opcode = mSubtarget.HasAVX512 ? X86.AVX512_FsFLD0SD : (mSubtarget.HasSSE2 ? X86.FsFLD0SD : X86.LD_Fp064);
		default: return .None;
		}
		return FastEmitInst(opcode, mTLI.GetRegClassFor(type));
	}
}

extension X86TargetLowering
{
	public override FastISel CreateFastISel(FunctionLoweringInfo funcInfo, TargetLibraryInfo libInfo) => new X86FastISel(funcInfo, libInfo, mSubtarget);
}
