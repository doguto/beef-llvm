// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/AutoUpgrade.cpp: the intrinsics of targets other than X86
using System;
using System.Collections;

namespace BeefLLVM.IR;

extension AutoUpgrade
{
	const int cLocalAddress = 3;
	const int cSharedClusterAddress = 7;

	IRFunction Declare(StringView name, params Span<IRType> overloads) => Intrinsic.Get(name).Declare(mModule, params overloads);

	/// Gives the function another name, so that its own is free.
	void RenameOld(IRFunction func)
	{
		let name = scope String(func.Name);
		mModule.mSymbols.SetName(func, scope $"{name}.old");
	}

	static bool ConsumeFront(ref StringView text, StringView prefix)
	{
		if (!text.StartsWith(prefix))
			return false;
		text.RemoveFromStart(prefix.Length);
		return true;
	}

	/// Whether the text is one of the digits 2 to 4 that count vectors, and either nothing or a dot and a scalable type.
	static bool IsVectorCount(StringView text) => !text.IsEmpty && (text[0] >= '2') && (text[0] <= '4') &&
		((text.Length == 1) || ((text.Length > 5) && text.Substring(2).StartsWith("nxv") && (text[5].IsLower || text[5].IsDigit)));

	static IRType FirstParam(IRFunction func) => (func.mValueType.NumParams > 0) ? func.mValueType.GetParam(0) : func.mValueType.ReturnType;

	/// Returns whether calls must be upgraded, to use replacement if there is one.
	bool FindTargetUpgrade(IRFunction func, StringView name, ref IRFunction replacement)
	{
		var rest = name;
		if (ConsumeFront(ref rest, "arm."))
			return FindARMUpgrade(func, rest, true, ref replacement);
		if (ConsumeFront(ref rest, "aarch64."))
			return FindARMUpgrade(func, rest, false, ref replacement);
		if (ConsumeFront(ref rest, "amdgcn."))
			return FindAMDGCNUpgrade(func, rest, ref replacement);
		if (ConsumeFront(ref rest, "nvvm."))
			return FindNVVMUpgrade(func, rest, ref replacement);
		if (ConsumeFront(ref rest, "riscv."))
			return FindRISCVUpgrade(func, rest, ref replacement);
		if (ConsumeFront(ref rest, "wasm."))
			return FindWasmUpgrade(func, rest, ref replacement);
		return false;
	}

	/// For intrinsics of ARM and AArch64.
	bool FindARMUpgrade(IRFunction func, StringView name, bool isARM, ref IRFunction replacement)
	{
		let type = func.mValueType;
		let result = type.ReturnType;
		if (name.StartsWith("rbit"))
			replacement = Declare("llvm.bitreverse", FirstParam(func));
		else if (name == "thread.pointer")
			replacement = Declare("llvm.thread.pointer", result);
		if (replacement != null)
			return true;

		var rest = name;
		if (ConsumeFront(ref rest, "neon."))
		{
			let target = isARM ? "arm" : "aarch64";
			// These took vectors of i8.
			if ((rest == "bfdot.v2f32.v8i8") || (rest == "bfdot.v4f32.v16i8"))
				replacement = Declare(scope $"llvm.{target}.neon.bfdot", result, mContext.GetVector(mContext.GetSimple(.BFloat), (.)(result.PrimitiveSizeInBits / 16)));
			else if (IsOneOf(rest, "bfmmla.v4f32.v16i8 bfmlalb.v4f32.v16i8 bfmlalt.v4f32.v16i8"))
				replacement = Declare(scope $"llvm.{target}.neon.{rest.Substring(0, rest.IndexOf('.'))}");
			if ((replacement != null) || rest.StartsWith("bfdot.") || rest.StartsWith("bfm"))
				return replacement != null;
			return isARM ? FindNeonUpgrade(func, rest, ref replacement) : FindAArch64NeonUpgrade(func, rest, ref replacement);
		}
		if (!isARM)
			return ConsumeFront(ref rest, "sve.") && FindSVEUpgrade(func, rest, ref replacement);
		if (rest == "mve.vctp64")
		{
			// The result had 4 elements.
			if (!result.IsVector || (result.NumElements != 4))
				return false;
			RenameOld(func);
			return true;
		}
		if (rest.StartsWith("mve.vrintn.v"))
		{
			replacement = Declare("llvm.roundeven", FirstParam(func));
			return true;
		}
		return IsOneOf(rest, cOldMVE);
	}

	/// These have masks of 2 elements now, instead of 4.
	const String cOldMVE = "mve.mull.int.predicated.v2i64.v4i32.v4i1 mve.vqdmull.predicated.v2i64.v4i32.v4i1 mve.vldr.gather.base.predicated.v2i64.v2i64.v4i1 mve.vldr.gather.base.wb.predicated.v2i64.v2i64.v4i1 mve.vldr.gather.offset.predicated.v2i64.p0i64.v2i64.v4i1 mve.vldr.gather.offset.predicated.v2i64.p0.v2i64.v4i1 mve.vstr.scatter.base.predicated.v2i64.v2i64.v4i1 mve.vstr.scatter.base.wb.predicated.v2i64.v2i64.v4i1 mve.vstr.scatter.offset.predicated.p0i64.v2i64.v2i64.v4i1 mve.vstr.scatter.offset.predicated.p0.v2i64.v2i64.v4i1 cde.vcx1q.predicated.v2i64.v4i1 cde.vcx1qa.predicated.v2i64.v4i1 cde.vcx2q.predicated.v2i64.v4i1 cde.vcx2qa.predicated.v2i64.v4i1 cde.vcx3q.predicated.v2i64.v4i1 cde.vcx3qa.predicated.v2i64.v4i1";

	const (StringView mOld, StringView mNew)[?] cOldNeon = .(("vclz.", "ctlz"), ("vcnt.", "ctpop"), ("vqadds.", "sadd.sat"), ("vqaddu.", "uadd.sat"),
		("vqsubs.", "ssub.sat"), ("vqsubu.", "usub.sat"), ("vrinta.", "round"), ("vrintn.", "roundeven"), ("vrintm.", "floor"), ("vrintp.", "ceil"),
		("vrintx.", "rint"), ("vrintz.", "trunc"));

	bool FindNeonUpgrade(IRFunction func, StringView name, ref IRFunction replacement)
	{
		let type = func.mValueType;
		for (let (old, current) in cOldNeon)
		{
			if (name.StartsWith(old))
			{
				replacement = Declare(scope $"llvm.{current}", FirstParam(func));
				return true;
			}
		}
		// Stores were not overloaded on the type of the pointer: vst1.v16i8 or vst2lane.v8i8, for example.
		if (!name.StartsWith("vst") || (name.Length < 6) || (name[3] < '1') || (name[3] > '4'))
			return false;
		var rest = name.Substring(4);
		let isLane = (name[3] != '1') && ConsumeFront(ref rest, "lane");
		if (!rest.StartsWith(".v"))
			return false;
		for (let c in rest.Substring(2))
		{
			if (!c.IsLower && !c.IsDigit)
				return false;
		}
		let vectors = type.NumParams - (isLane ? 3 : 2);
		if ((vectors < (isLane ? 2 : 1)) || (vectors > 4))
			return false;
		replacement = Declare(scope $"llvm.arm.neon.vst{vectors}{isLane ? "lane" : ""}", type.GetParam(0), type.GetParam(1));
		return true;
	}

	bool FindAArch64NeonUpgrade(IRFunction func, StringView name, ref IRFunction replacement)
	{
		let type = func.mValueType;
		if (name.StartsWith("frintn"))
			replacement = Declare("llvm.roundeven", FirstParam(func));
		else if (name.StartsWith("rbit"))
			replacement = Declare("llvm.bitreverse", FirstParam(func));
		else if (name.StartsWith("addp") && (type.NumParams == 2) && type.ReturnType.IsVector && type.ReturnType.ElementType.IsFloatingPoint)
			replacement = Declare("llvm.aarch64.neon.faddp", type.ReturnType);
		// Replaced by fptrunc.
		return (replacement != null) || name.StartsWith("bfcvt");
	}

	bool FindSVEUpgrade(IRFunction func, StringView name, ref IRFunction replacement)
	{
		let type = func.mValueType;
		let result = type.ReturnType;
		let count = type.NumParams;
		if (IsOneOf(name, "bfdot.lane bfmlalb.lane bfmlalt.lane"))
			replacement = Declare(scope $"llvm.aarch64.sve.{name}.v2");
		else if (IsOneOf(name, "fcvt.bf16f32 fcvtnt.bf16f32"))
			return true;
		else if (name.StartsWith("addqv"))
		{
			if (result.IsFPOrFPVector && (count > 1))
				replacement = Declare("llvm.aarch64.sve.faddqv", result, type.GetParam(1));
		}
		else if (name.StartsWith("ld"))
		{
			if (IsVectorCount(name.Substring(2)) && result.IsVector && (count > 0) && type.GetParam(0).IsVector)
				replacement = Declare(scope $"llvm.aarch64.sve.{name.Substring(0, 3)}.sret", type.GetParam(0).WithScalarType(result.ElementType));
		}
		else if (name.StartsWith("tuple.get"))
			replacement = Declare("llvm.vector.extract", result, FirstParam(func));
		else if (name.StartsWith("tuple.set"))
		{
			if (count == 3)
				replacement = Declare("llvm.vector.insert", type.GetParam(0), type.GetParam(2), type.GetParam(1));
		}
		else if (name.StartsWith("tuple.create"))
		{
			if (IsVectorCount(name.Substring(12)) && (count > 1))
				replacement = Declare("llvm.vector.insert", result, type.GetParam(1));
		}
		else if (name.StartsWith("rev.nxv"))
			replacement = Declare("llvm.vector.reverse", result);
		return replacement != null;
	}

	static bool IsWMMA(IRFunction func, int count, StringView name) => (func.mIntrinsic != null) && (func.mValueType.NumParams == count) && (func.mIntrinsic.mName == name);
	/// These have another operand now, to clamp the result.
	static bool IsOldWMMA(IRFunction func) => IsWMMA(func, 7, "llvm.amdgcn.wmma.i32.16x16x64.iu8") || IsWMMA(func, 8, "llvm.amdgcn.swmmac.i32.16x16x128.iu8");

	bool FindAMDGCNUpgrade(IRFunction func, StringView name, ref IRFunction replacement)
	{
		let type = func.mValueType;
		if (name == "alignbit")
			replacement = Declare("llvm.fshr", type.ReturnType);
		else if (name.StartsWith("ldexp.") && (type.NumParams > 1))
			replacement = Declare("llvm.ldexp", type.ReturnType, type.GetParam(1));
		if (replacement != null)
			return true;
		// Replaced by atomicrmw.
		if (name.StartsWith("atomic."))
			return IsOneOf(name, "atomic.inc* atomic.dec* atomic.cond.sub* atomic.csub*");
		if (IsOldWMMA(func))
			return true;
		var rest = name;
		if (!ConsumeFront(ref rest, "ds.") && !ConsumeFront(ref rest, "global.atomic.") && !ConsumeFront(ref rest, "flat.atomic."))
			return false;
		return IsOneOf(rest, "fadd* fmin* fmax*") && !IsOneOf(rest, "fmin.num* fmax.num*");
	}

	bool FindRISCVUpgrade(IRFunction func, StringView name, ref IRFunction replacement)
	{
		let type = func.mValueType;
		bool isOld = false;
		var base_ = name;
		if (IsOneOf(name, "aes32dsi aes32dsmi aes32esi aes32esmi"))
			isOld = (type.NumParams > 2) && !type.GetParam(2).IsIntegerOf(32);
		else
		{
			for (let prefix in StringView[?]("sm4ks", "sm4ed", "sha256sig0", "sha256sig1", "sha256sum0", "sha256sum1", "sm3p0", "sm3p1"))
			{
				if (!name.StartsWith(prefix))
					continue;
				base_ = prefix;
				isOld = type.ReturnType.IsIntegerOf(64) || (prefix.StartsWith("sm4") && (type.NumParams > 2) && !type.GetParam(2).IsIntegerOf(32));
			}
		}
		if (isOld)
			replacement = Replace(func, scope $"llvm.riscv.{base_}");
		return isOld;
	}

	bool FindWasmUpgrade(IRFunction func, StringView name, ref IRFunction replacement)
	{
		let result = func.mValueType.ReturnType;
		if (name.StartsWith("fma."))
			replacement = Replace(func, "llvm.wasm.relaxed.madd", result);
		else if (name.StartsWith("fms."))
			replacement = Replace(func, "llvm.wasm.relaxed.nmadd", result);
		else if (name.StartsWith("laneselect."))
			replacement = Replace(func, "llvm.wasm.relaxed.laneselect", result);
		else if ((name == "dot.i8x16.i7x16.signed") || (name == "dot.i8x16.i7x16.add.signed"))
			replacement = Replace(func, scope $"llvm.wasm.relaxed.{name}");
		return replacement != null;
	}

	// NVVM

	const String cNVVMSpaces = "local* shared* global* constant* param*";
	/// These became other instructions, or intrinsics with other arguments.
	const String cOldNVVM = "abs.i abs.ll abs.bf16 abs.bf16x2 fabs.f fabs.ftz.f fabs.d ex2.approx.f ex2.approx.ftz.f ex2.approx.d ex2.approx.f16x2 atomic.load.add.f32.p* atomic.load.add.f64.p* atomic.load.inc.32.p* atomic.load.dec.32.p* bitcast.f2i bitcast.i2f bitcast.ll2d bitcast.d2ll rotate.b32 rotate.b64 rotate.right.b64 ldg.global.i.* ldg.global.f.* ldg.global.p.* barrier0 barrier.n barrier.sync.cnt barrier.sync barrier bar.sync barrier0.popc barrier0.and barrier0.or clz.ll popc.ll h2f swap.lo.hi.b64 tanh.approx.f32";

	static bool IsPointerCast(StringView name)
	{
		var rest = name;
		if (ConsumeFront(ref rest, "ptr.gen.to."))
			return IsOneOf(rest, cNVVMSpaces);
		if (!ConsumeFront(ref rest, "ptr."))
			return false;
		for (let space in StringView[?]("local", "shared", "global", "constant", "param"))
		{
			if (ConsumeFront(ref rest, space))
				return rest.StartsWith(".to.gen");
		}
		return false;
	}

	/// Whether the operation had integers in place of bfloat.
	static bool IsOldBF16(StringView name)
	{
		var rest = name;
		if (!name.EndsWith(".bf16") && !name.EndsWith(".bf16x2"))
			return false;
		if (ConsumeFront(ref rest, "fma.rn."))
			return IsOneOf(rest.Substring(0, rest.LastIndexOf('b')), " ftz. ftz.relu. ftz.sat. relu. sat.");
		if (ConsumeFront(ref rest, "fmax.") || ConsumeFront(ref rest, "fmin."))
			return IsOneOf(rest.Substring(0, rest.LastIndexOf('b')), " ftz. ftz.nan. ftz.nan.xorsign.abs. ftz.xorsign.abs. nan. nan.xorsign.abs. xorsign.abs.");
		return (name == "neg.bf16") || (name == "neg.bf16x2");
	}

	bool FindNVVMUpgrade(IRFunction func, StringView name, ref IRFunction replacement)
	{
		let type = func.mValueType;
		let result = type.ReturnType;
		let count = type.NumParams;
		// These correspond exactly to a general intrinsic.
		StringView general = "";
		if (count == 1)
			general = IsOneOf(name, "brev32 brev64") ? "llvm.bitreverse" : (name == "clz.i") ? "llvm.ctlz" : (name == "popc.i") ? "llvm.ctpop" : "";
		else if (count == 2)
		{
			general = IsOneOf(name, "max.s max.i max.ll") ? "llvm.smax" : IsOneOf(name, "min.s min.i min.ll") ? "llvm.smin" :
				IsOneOf(name, "max.us max.ui max.ull") ? "llvm.umax" : IsOneOf(name, "min.us min.ui min.ull") ? "llvm.umin" : "";
		}
		if (!general.IsEmpty)
		{
			replacement = Declare(general, result);
			return true;
		}
		if ((result.ScalarType.mKind != .BFloat) && IsOldBF16(name))
		{
			RenameOld(func);
			return true;
		}
		// Pointers to distributed shared memory have an address space of their own now, and copies to it another argument.
		if (name.StartsWith("mapa.shared.cluster") && result.IsPointer && (result.AddressSpace == cLocalAddress))
			replacement = Replace(func, "llvm.nvvm.mapa.shared.cluster");
		else if (name.StartsWith("cp.async.bulk.") && (count > 0) && type.GetParam(0).IsPointer)
		{
			let isShared = type.GetParam(0).AddressSpace == cLocalAddress;
			let isTensor = IsOneOf(name, "cp.async.bulk.tensor.g2s.im2col.3d cp.async.bulk.tensor.g2s.im2col.4d cp.async.bulk.tensor.g2s.im2col.5d cp.async.bulk.tensor.g2s.tile.1d cp.async.bulk.tensor.g2s.tile.2d cp.async.bulk.tensor.g2s.tile.3d cp.async.bulk.tensor.g2s.tile.4d cp.async.bulk.tensor.g2s.tile.5d");
			if ((isShared && (isTensor || IsOneOf(name, "cp.async.bulk.global.to.shared.cluster cp.async.bulk.shared.cta.to.cluster"))) ||
				(isTensor && (count >= 3) && !type.GetParam(count - 3).IsIntegerOf(1)))
				replacement = Replace(func, scope $"llvm.nvvm.{name}");
		}
		return (replacement != null) || IsOneOf(name, cOldNVVM) || IsPointerCast(name);
	}

	// Calls

	/// The value that stands for a call of an intrinsic without successor. Null after an error.
	Value UpgradeTargetCall(CallBase call, StringView name)
	{
		let builder = scope FoldingBuilder(call);
		let args = scope List<Value>();
		for (int i < call.mNumArgs)
			args.Add(call.GetOperand(i));
		let func = (IRFunction)call.Callee;
		Value result = null;
		var rest = name;
		if (args.Count == func.mValueType.NumParams)
		{
			if (ConsumeFront(ref rest, "nvvm."))
				result = UpgradeNVVMCall(call, rest, builder, args);
			else if (ConsumeFront(ref rest, "aarch64."))
				result = UpgradeAArch64Call(call, rest, builder, args);
			else if (ConsumeFront(ref rest, "arm."))
				result = UpgradeARMCall(call, rest, builder, args);
			else if (ConsumeFront(ref rest, "amdgcn."))
				result = UpgradeAMDGCNCall(call, rest, builder, args);
		}
		if ((result == null) && mError.IsEmpty)
			Unsupported(scope $"upgrading a call of '{func.Name}' with this signature");
		return result;
	}

	MemoryInst CreateAtomicRMW(FoldingBuilder builder, RMWOperation operation, Value pointer, Value value, AtomicOrdering ordering, StringView syncScope)
	{
		let inst = new MemoryInst(.AtomicRMW, value.mType, pointer, value) { mOperation = operation, mAlign = mModule.mDataLayout.StoreSize(value.mType) };
		inst.SetAtomic(ordering, syncScope);
		return builder.Insert(inst);
	}

	Value UpgradeNVVMCall(CallBase call, StringView name, FoldingBuilder builder, List<Value> args)
	{
		let type = call.mType;
		if (args.IsEmpty)
			return (name == "barrier0") ? builder.CreateIntrinsic(.NvvmBarrierCtaSyncAlignedAll, default, scope Value[](builder.GetInt32((uint64)0))) : null;
		let a = args[0];
		if (IsPointerCast(name))
			return builder.CreateAddrSpaceCast(a, type);
		if (name.StartsWith("ex2.approx."))
			return builder.CreateUnaryIntrinsic(name.StartsWith("ex2.approx.ftz") ? .NvvmEx2ApproxFtz : .NvvmEx2Approx, a);
		if (name.StartsWith("bitcast."))
			return builder.CreateBitCast(a, type);
		if (name.StartsWith("atomic.load.") && (args.Count > 1))
		{
			let operation = name.StartsWith("atomic.load.add") ? RMWOperation.FAdd : name.StartsWith("atomic.load.inc") ? RMWOperation.UIncWrap : RMWOperation.UDecWrap;
			return CreateAtomicRMW(builder, operation, a, args[1], .SequentiallyConsistent, "");
		}
		if (name.StartsWith("ldg.global.") && (args.Count > 1))
		{
			let align = GetAlignment(args[1]);
			if (align == null)
				return null;
			let load = builder.CreateAlignedLoad(type, builder.CreateAddrSpaceCast(a, mContext.GetPointer(1)), Math.Max(align.Value, 1));
			load.SetMetadata((.)MDKind.InvariantLoad, mContext.GetTuple());
			return load;
		}
		let int64 = mContext.Int64Type;
		switch (name)
		{
		case "abs.i", "abs.ll":
			let negated = builder.CreateNeg(a, "neg");
			return builder.CreateSelect(builder.CreateICmp(.ISGE, a, mContext.GetNull(a.mType), "abs.cond"), a, negated, "abs");
		case "abs.bf16", "abs.bf16x2":
			let bfloat = mContext.GetSimple(.BFloat);
			let absolute = builder.CreateUnaryIntrinsic(.NvvmFabs, builder.CreateBitCast(a, (name == "abs.bf16") ? bfloat : mContext.GetVector(bfloat, 2)));
			return builder.CreateBitCast(absolute, type);
		case "fabs.f", "fabs.d": return builder.CreateUnaryIntrinsic(.NvvmFabs, a);
		case "fabs.ftz.f": return builder.CreateUnaryIntrinsic(.NvvmFabsFtz, a);
		case "clz.ll":
			// This returned an i32.
			let zeros = builder.CreateIntrinsic(.Ctlz, scope IRType[](a.mType), scope Value[](a, mContext.GetBool(false)), .(), "ctlz");
			return builder.CreateTrunc(zeros, mContext.Int32Type, "ctlz.trunc");
		case "popc.ll":
			let bits = builder.CreateIntrinsic(.Ctpop, scope IRType[](a.mType), scope Value[](a), .(), "ctpop");
			return builder.CreateTrunc(bits, mContext.Int32Type, "ctpop.trunc");
		case "h2f": return builder.CreateIntrinsic(.ConvertFromFp16, scope IRType[](mContext.FloatType), scope Value[](a), .(), "h2f");
		case "rotate.b32", "rotate.b64", "rotate.right.b64":
			if (args.Count < 2)
				return null;
			let amount = (name == "rotate.b32") ? args[1] : builder.CreateZExt(args[1], int64);
			return builder.CreateIntrinsic((name == "rotate.right.b64") ? .Fshr : .Fshl, scope IRType[](a.mType), scope Value[](a, a, amount));
		case "swap.lo.hi.b64": return builder.CreateIntrinsic(.Fshl, scope IRType[](int64), scope Value[](a, a, builder.GetInt64(32)));
		case "tanh.approx.f32": return builder.CreateUnaryIntrinsic(.Tanh, a, InstFlags.ApproxFunc);
		case "barrier.n", "bar.sync": return builder.CreateIntrinsic(.NvvmBarrierCtaSyncAlignedAll, default, args);
		case "barrier": return builder.CreateIntrinsic(.NvvmBarrierCtaSyncAlignedCount, default, args);
		case "barrier.sync": return builder.CreateIntrinsic(.NvvmBarrierCtaSyncAll, default, args);
		case "barrier.sync.cnt": return builder.CreateIntrinsic(.NvvmBarrierCtaSyncCount, default, args);
		case "barrier0.popc", "barrier0.and", "barrier0.or":
			let zero = builder.GetInt32((uint64)0);
			let condition = builder.CreateICmpNE(a, zero);
			let id = (name == "barrier0.popc") ? IntrinsicID.NvvmBarrierCtaRedPopcAlignedAll :
				(name == "barrier0.and") ? IntrinsicID.NvvmBarrierCtaRedAndAlignedAll : IntrinsicID.NvvmBarrierCtaRedOrAlignedAll;
			return builder.CreateZExt(builder.CreateIntrinsic(id, default, scope Value[](zero, condition)), type);
		}
		if (!name.EndsWith(".old") || !IsOldBF16(name.Substring(0, name.Length - 4)))
			return null;
		// Upstream gives the old function another name at each call. It has one already here.
		let current = Declare(scope $"llvm.nvvm.{name.Substring(0, name.Length - 4)}");
		if (args.Count != current.mValueType.NumParams)
			return null;
		for (var arg in ref args)
		{
			let wanted = current.mValueType.GetParam(@arg.Index);
			if (arg.mType.IsInteger && (wanted.ScalarType.mKind == .BFloat))
				arg = builder.CreateBitCast(arg, wanted);
		}
		let result = builder.CreateCall(current, args);
		return type.IsInteger ? builder.CreateBitCast(result, type) : result;
	}

	Value UpgradeAArch64Call(CallBase call, StringView name, FoldingBuilder builder, List<Value> args)
	{
		let bfloat = mContext.GetSimple(.BFloat);
		int32[8] all = .(0, 1, 2, 3, 4, 5, 6, 7);
		if (name.StartsWith("neon.bfcvtn2"))
		{
			if (args.Count != 2)
				return null;
			let low = builder.CreateShuffleVector(args[0], Span<int32>(&all, 4));
			return builder.CreateShuffleVector(low, builder.CreateFPTrunc(args[1], low.mType), all);
		}
		if (args.IsEmpty)
			return null;
		if (name.StartsWith("neon.bfcvtn"))
		{
			let type = mContext.GetVector(bfloat, 4);
			return builder.CreateShuffleVector(builder.CreateFPTrunc(args[0], type), mContext.GetNull(type), all);
		}
		if (name.StartsWith("neon.bfcvt"))
			return builder.CreateFPTrunc(args[0], bfloat);
		// The predicate was made for the smallest element type rather than the largest.
		let old = mContext.GetVector(mContext.Int1Type, 8, true);
		if ((args.Count != 3) || (args[1].mType != old))
			return null;
		args[1] = builder.CreateIntrinsic(.Aarch64SveConvertToSvbool, scope IRType[](old), scope Value[](args[1]));
		args[1] = builder.CreateIntrinsic(.Aarch64SveConvertFromSvbool, scope IRType[](mContext.GetVector(mContext.Int1Type, 4, true)), scope Value[](args[1]));
		let id = (name == "sve.fcvt.bf16f32") ? IntrinsicID.Aarch64SveFcvtBf16f32V2 : IntrinsicID.Aarch64SveFcvtntBf16f32V2;
		return builder.CreateIntrinsic(id, default, args, .(), call.Name);
	}

	Value UpgradeARMCall(CallBase call, StringView name, FoldingBuilder builder, List<Value> args)
	{
		let two = mContext.GetVector(mContext.Int1Type, 2);
		let four = mContext.GetVector(mContext.Int1Type, 4);
		if (name == "mve.vctp64.old")
		{
			// Predicate casts to the old type.
			let mask = builder.CreateIntrinsic(.ArmMveVctp64, default, args, .(), call.Name);
			let bits = builder.CreateIntrinsic(.ArmMvePredV2i, scope IRType[](two), scope Value[](mask));
			return builder.CreateIntrinsic(.ArmMvePredI2v, scope IRType[](four), scope Value[](bits));
		}
		let intrinsic = Intrinsic.Lookup(scope $"llvm.arm.{name.Substring(0, name.IndexOf(".predicated"))}.predicated");
		if ((intrinsic == null) || (args.Count < 3))
			return null;
		let types = scope List<IRType>();
		if (name.StartsWith("cde."))
			types.Add(args[1].mType);
		else if (name.StartsWith("mve.vstr.scatter.offset."))
		{
			types.Add(args[0].mType);
			types.Add(args[1].mType);
			types.Add(args[2].mType);
		}
		else
		{
			let isPair = name.StartsWith("mve.vldr.gather.base.wb.") || name.StartsWith("mve.vstr.scatter.");
			types.Add(isPair ? args[0].mType : call.mType);
			types.Add(args[0].mType);
			if (name.StartsWith("mve.vldr.gather.offset."))
				types.Add(args[1].mType);
		}
		types.Add(two);
		for (var arg in ref args)
		{
			if (arg.mType.ScalarSizeInBits != 1)
				continue;
			let bits = builder.CreateIntrinsic(.ArmMvePredV2i, scope IRType[](four), scope Value[](arg));
			arg = builder.CreateIntrinsic(.ArmMvePredI2v, scope IRType[](two), scope Value[](bits));
		}
		return builder.CreateCall(intrinsic.Declare(mModule, params types), args, call.Name);
	}

	/// The arguments are a pointer, a value, and in most cases ordering, scope, and whether the access is volatile.
	Value UpgradeAMDGCNCall(CallBase call, StringView name, FoldingBuilder builder, List<Value> args)
	{
		let func = (IRFunction)call.Callee;
		if (IsOldWMMA(func))
		{
			let types = scope List<IRType>();
			for (let index in int[?](4, 1, 3, 5))
			{
				if ((args.Count == 8) || (types.Count < 2))
					types.Add(args[index].mType);
			}
			args.Add(mContext.GetBool(false));
			builder.mBundleSource = call;
			let result = builder.CreateCall(func.mIntrinsic.Declare(mModule, params types), args);
			result.mTailKind = call.mTailKind;
			result.mCallingConv = call.mCallingConv;
			result.mAttributes.CopyFrom(call.mAttributes);
			CopyMetadata(call, result);
			return result;
		}
		if ((args.Count < 2) || !args[0].mType.IsPointer || (args[1].mType != call.mType))
			return null;
		RMWOperation operation;
		if (name.StartsWith("atomic."))
			operation = name.StartsWith("atomic.inc") ? .UIncWrap : name.StartsWith("atomic.dec") ? .UDecWrap : name.StartsWith("atomic.cond.sub") ? .USubCond : .USubSat;
		else
			operation = name.Contains(".fadd") ? .FAdd : name.Contains(".fmin") ? .FMin : .FMax;
		var ordering = AtomicOrdering.SequentiallyConsistent;
		if ((args.Count > 2) && (args[2] is ConstantInt))
		{
			// As in C++, where 3 is for consume.
			switch (((ConstantInt)args[2]).ZExtValue)
			{
			case 2: ordering = .Monotonic;
			case 4: ordering = .Acquire;
			case 5: ordering = .Release;
			case 6: ordering = .AcquireRelease;
			default:
			}
		}
		// There was one with vectors of i16 instead of bfloat.
		let type = call.mType;
		var value = args[1];
		if (type.IsVector && type.ElementType.IsIntegerOf(16))
			value = builder.CreateBitCast(value, type.WithScalarType(mContext.GetSimple(.BFloat)));
		// The scope argument never worked. This one still produces the instruction in any case.
		let inst = CreateAtomicRMW(builder, operation, args[0], value, ordering, "agent");
		let space = args[0].mType.AddressSpace;
		if (space != cLocalAddress)
		{
			inst.SetMetadata(mContext.GetMDKind("amdgpu.no.fine.grained.memory"), mContext.GetTuple());
			if ((operation == .FAdd) && (type == mContext.FloatType))
				inst.SetMetadata(mContext.GetMDKind("amdgpu.ignore.denormal.mode"), mContext.GetTuple());
		}
		if (space == 0)
		{
			// The address space of the stack is excluded.
			inst.SetMetadata((.)MDKind.NoAliasAddrSpace, mContext.GetTuple(MakeInt(mContext.Int32Type, 5), MakeInt(mContext.Int32Type, 6)));
		}
		if (args.Count > 4)
		{
			let isVolatile = args[4] as ConstantInt;
			inst.SetVolatile((isVolatile == null) || (isVolatile.ZExtValue != 0));
		}
		return builder.CreateBitCast(inst, type);
	}

	static void CopyMetadata(Instruction from, Instruction to)
	{
		if (from.mMetadata == null)
			return;
		for (let attachment in from.mMetadata)
			to.SetMetadata(attachment.mKind, attachment.mNode);
	}

	/// Changes a call of an intrinsic that has a successor with other arguments or another result. The name is the one of the successor. False if this
	/// is not needed.
	bool UpgradeTargetReplacement(CallBase call, IRFunction replacement, StringView name)
	{
		let func = (IRFunction)call.Callee;
		if (func == replacement)
			return false;
		let args = scope List<Value>();
		for (int i < call.mNumArgs)
			args.Add(call.GetOperand(i));
		let builder = scope FoldingBuilder(call);
		let type = call.mType;
		let old = func.Name.Substring(5);
		var rest = name.Substring(5);
		if (IsOneOf(rest, "bitreverse ctpop convert.from.fp16 arm.neon.vst1 arm.neon.vst2 arm.neon.vst3 arm.neon.vst4 arm.neon.vst2lane arm.neon.vst3lane arm.neon.vst4lane"))
			ReplaceCall(call, builder.CreateCall(replacement, args));
		else if (IsOneOf(rest, "arm.neon.bfdot arm.neon.bfmmla arm.neon.bfmlalb arm.neon.bfmlalt aarch64.neon.bfdot aarch64.neon.bfmmla aarch64.neon.bfmlalb aarch64.neon.bfmlalt"))
		{
			let wanted = mContext.GetVector(mContext.GetSimple(.BFloat), (.)(args[1].mType.PrimitiveSizeInBits / 16));
			args[1] = builder.CreateBitCast(args[1], wanted);
			args[2] = builder.CreateBitCast(args[2], wanted);
			ReplaceCall(call, builder.CreateCall(replacement, args));
		}
		else if (IsOneOf(rest, "aarch64.sve.bfdot.lane.v2 aarch64.sve.bfmlalb.lane.v2 aarch64.sve.bfmlalt.lane.v2") && (args.Count == 4) && (args[3] is ConstantInt))
		{
			args[3] = builder.GetInt32(((ConstantInt)args[3]).ZExtValue);
			ReplaceCall(call, builder.CreateCall(replacement, args));
		}
		else if (IsOneOf(rest, "aarch64.sve.ld2.sret aarch64.sve.ld3.sret aarch64.sve.ld4.sret"))
		{
			// The vectors used to be one large vector.
			let count = rest[14] - '0';
			let load = builder.CreateCall(replacement, args);
			Value result = mContext.GetPoison(type);
			for (int i < count)
				result = builder.CreateInsertVector(type, result, builder.CreateExtractValue(load, (uint32)i), (.)(i * (int)type.NumElements / count));
			ReplaceCall(call, result);
		}
		else if (old.StartsWith("aarch64.sve.tuple.create"))
		{
			let count = args.Count;
			Value result = mContext.GetPoison(type);
			for (int i < count)
				result = builder.CreateInsertVector(type, result, args[i], (.)(i * (int)type.NumElements / count));
			ReplaceCall(call, result);
		}
		else if (old.StartsWith("aarch64.sve.tuple.") && (args[1] is ConstantInt))
		{
			// Indices were those of vectors, not of elements.
			let index = ((ConstantInt)args[1]).ZExtValue;
			if (old.StartsWith("aarch64.sve.tuple.get"))
				ReplaceCall(call, builder.CreateCall(replacement, scope Value[](args[0], builder.GetInt64(index * type.NumElements))));
			else
				ReplaceCall(call, builder.CreateCall(replacement, scope Value[](args[0], args[2], builder.GetInt64(index * args[2].mType.NumElements))));
		}
		else if (ConsumeFront(ref rest, "riscv.") && IsOneOf(rest, "aes32dsi aes32dsmi aes32esi aes32esmi sm4ks sm4ed sha256sig0 sha256sig1 sha256sum0 sha256sum1 sm3p0 sm3p1"))
		{
			// The operation has only 32 bits, and the immediate operand used to be an i8.
			for (int i < Math.Min(args.Count, 2))
			{
				if (type.IsIntegerOf(64))
					args[i] = builder.CreateTrunc(args[i], mContext.Int32Type);
			}
			if (args.Count > 2)
			{
				if (!(args[2] is ConstantInt))
				{
					Unsupported(scope $"upgrading a call of '{func.Name}' with this signature");
					return true;
				}
				args[2] = builder.GetInt32(((ConstantInt)args[2]).ZExtValue);
			}
			let result = builder.CreateCall(replacement, args);
			let value = (type == result.mType) ? result : builder.CreateSExt(result, type);
			result.TakeName(call);
			ReplaceCall(call, value, false);
		}
		else if (ConsumeFront(ref rest, "nvvm.") && (rest == "mapa.shared.cluster"))
		{
			let result = builder.CreateCall(replacement, args);
			let value = builder.CreateAddrSpaceCast(result, mContext.GetPointer(cLocalAddress));
			result.TakeName(call);
			ReplaceCall(call, value, false);
		}
		else if (rest.StartsWith("cp.async.bulk."))
		{
			if (args[0].mType.AddressSpace == cLocalAddress)
				args[0] = builder.CreateAddrSpaceCast(args[0], mContext.GetPointer(cSharedClusterAddress));
			// The flag for the group of thread arrays, which is new.
			if (rest.StartsWith("cp.async.bulk.tensor.") && !call.GetOperand(call.mNumArgs - 3).mType.IsIntegerOf(1))
				args.Add(builder.GetInt32((uint64)0));
			ReplaceCall(call, builder.CreateCall(replacement, args));
		}
		else
			return false;
		return true;
	}

	[Test]
	static void TestOldTargetNames()
	{
		Test.Assert(IsOldBF16("fma.rn.bf16") && IsOldBF16("fmax.ftz.nan.xorsign.abs.bf16x2") && IsOldBF16("neg.bf16"));
		Test.Assert(!IsOldBF16("fma.rn.f16") && !IsOldBF16("fma.rn.nan.bf16") && !IsOldBF16("add.rn.bf16"));
		Test.Assert(IsPointerCast("ptr.gen.to.local.p5.p0") && IsPointerCast("ptr.shared.to.gen.p0.p3") && !IsPointerCast("ptr.shared.p3"));
		Test.Assert(IsVectorCount("2") && IsVectorCount("4.nxv8i16.nxv4i1") && !IsVectorCount("1.nxv4i32") && !IsVectorCount("2q"));
	}
}
