// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of llvm/lib/IR/AutoUpgrade.cpp: the intrinsics of X86
using System;
using System.Collections;

namespace BeefLLVM.IR;

extension AutoUpgrade
{
	/// Names of intrinsics after "llvm.x86.". A group starts with the prefix that its names have in common, and a name that starts with the prefix
	/// of a group can only be in that one. "*" stands for any text.
	const String cOldX86 = """
		avx.: blend.p* cvt.ps2.pd.256 cvtdq2.pd.256 cvtdq2.ps.256 movnt.* sqrt.p* storeu.* vbroadcast.s* vbroadcastf128* vextractf128.* vinsertf128.*
		vperm2f128.* vpermil.*
		avx2.: movntdqa pabs.* padds.* paddus.* pblendd.* pblendw pbroadcast* pcmpeq.* pcmpgt.* pmax* pmin* pmovsx* pmovzx* pmul.dq pmulu.dq psll.dq*
		psrl.dq* psubs.* psubus.* vbroadcast* vbroadcasti128 vextracti128 vinserti128 vperm2i128
		avx512.mask.: add.p* and.* andn.* broadcast.s* broadcastf32x4.* broadcastf32x8.* broadcastf64x2.* broadcastf64x4.* broadcasti32x4.*
		broadcasti32x8.* broadcasti64x2.* broadcasti64x4.* cmp.b* cmp.d* cmp.q* cmp.w* compress.b* compress.d* compress.p* compress.q* compress.store.*
		compress.w* conflict.* cvtdq2pd.* cvtdq2ps.* cvtpd2dq.256 cvtpd2ps.256 cvtps2pd.128 cvtps2pd.256 cvtqq2pd.* cvtqq2ps.256 cvtqq2ps.512
		cvttpd2dq.256 cvttps2dq.128 cvttps2dq.256 cvtudq2pd.* cvtudq2ps.* cvtuqq2pd.* cvtuqq2ps.256 cvtuqq2ps.512 dbpsadbw.* div.p* expand.b* expand.d*
		expand.load.* expand.p* expand.q* expand.w* fpclass.p* insert* load.* loadu.* lzcnt.* max.p* min.p* movddup* move.s* movshdup* movsldup* mul.p*
		or.* pabs.* packssdw.* packsswb.* packusdw.* packuswb.* padd.* padds.* paddus.* palignr.* pand.* pandn.* pavg* pbroadcast* pcmpeq.* pcmpgt.*
		perm.df.* perm.di.* permvar.* pmaddubs.w.* pmaddw.d.* pmax* pmin* pmov.qd.256 pmov.qd.512 pmov.wb.256 pmov.wb.512 pmovsx* pmovzx* pmul.dq.*
		pmul.hr.sw.* pmulh.w.* pmulhu.w.* pmull.* pmultishift.qb.* pmulu.dq.* por.* prol.* prolv.* pror.* prorv.* pshuf.b.* pshuf.d.* pshufh.w.*
		pshufl.w.* psll.d* psll.q* psll.w* pslli* psllv* psra.d* psra.q* psra.w* psrai* psrav* psrl.d* psrl.q* psrl.w* psrli* psrlv* psub.* psubs.*
		psubus.* pternlog.* punpckh* punpckl* pxor.* shuf.f* shuf.i* shuf.p* sqrt.p* store.b.* store.d.* store.p* store.q.* store.w.* store.ss storeu.*
		sub.p* ucmp.* unpckh.* unpckl.* valign.* vcvtph2ps.128 vcvtph2ps.256 vextract* vfmadd.* vfmaddsub.* vfnmadd.* vfnmsub.* vpdpbusd.* vpdpbusds.*
		vpdpwssd.* vpdpwssds.* vpermi2var.* vpermil.p* vpermilvar.* vpermt2var.* vpmadd52* vpshld.* vpshldv.* vpshrd.* vpshrdv.* vpshufbitqmb.* xor.*
		avx512.mask3.: vfmadd.* vfmaddsub.* vfmsub.* vfmsubadd.* vfnmsub.*
		avx512.maskz.: pternlog.* vfmadd.* vfmaddsub.* vpdpbusd.* vpdpbusds.* vpdpwssd.* vpdpwssds.* vpermt2var.* vpmadd52* vpshldv.* vpshrdv.*
		avx512.: movntdqa pmul.dq.512 pmulu.dq.512 broadcastm* cmp.p* cvtb2mask.* cvtd2mask.* cvtmask2* cvtq2mask.* cvtusi2sd cvtw2mask.* kand.w kandn.w
		knot.w kor.w kortestc.w kortestz.w kunpck* kxnor.w kxor.w padds.* pbroadcast* prol* pror* psll.dq* psrl.dq* psubs.* ptestm* ptestnm* storent.*
		vbroadcast.s* vpshld.* vpshrd.*
		fma.: vfmadd.* vfmsub.* vfmsubadd.* vfnmadd.* vfnmsub.*
		fma4.: vfmadd.s*
		sse.: add.ss cvtsi2ss cvtsi642ss div.ss mul.ss sqrt.p* sqrt.ss storeu.* sub.ss
		sse2.: add.sd cvtdq2pd cvtdq2ps cvtps2pd cvtsi2sd cvtsi642sd cvtss2sd div.sd mul.sd padds.* paddus.* pcmpeq.* pcmpgt.* pmaxs.w pmaxu.b pmins.w
		pminu.b pmulu.dq pshuf* psll.dq* psrl.dq* psubs.* psubus.* sqrt.p* sqrt.sd storel.dq storeu.* sub.sd
		sse41.: blendp* movntdqa pblendw pmaxsb pmaxsd pmaxud pmaxuw pminsb pminsd pminud pminuw pmovsx* pmovzx* pmuldq
		sse42.: crc32.64.8
		sse4a.: movnt.*
		ssse3.: pabs.b.128 pabs.d.128 pabs.w.128
		xop.: vpcmov vpcmov.256 vpcom* vprot*
		: addcarry.u32 addcarry.u64 addcarryx.u32 addcarryx.u64 subborrow.u32 subborrow.u64 vcvtph2ps.*
		""";

	/// Whether the name is one of those listed. A "*" at the end of a listed name stands for any text.
	public static bool IsOneOf(StringView name, StringView list)
	{
		for (let pattern in list.Split(' '))
		{
			if (pattern.EndsWith('*') ? name.StartsWith(pattern.Substring(0, pattern.Length - 1)) : (name == pattern))
				return true;
		}
		return false;
	}

	/// Intrinsics for which there are other instructions or other intrinsics now.
	static bool IsOldX86(StringView name)
	{
		var rest = name;
		bool isGroup = false;
		for (let word in cOldX86.Split(scope char8[](' ', '\t', '\n'), StringSplitOptions.RemoveEmptyEntries))
		{
			if (word.EndsWith(':'))
			{
				if (isGroup)
					return false;
				let prefix = word.Substring(0, word.Length - 1);
				isGroup = name.StartsWith(prefix);
				if (isGroup)
					rest = name.Substring(prefix.Length);
			}
			else if (isGroup && IsOneOf(rest, word))
				return true;
		}
		return false;
	}

	/// Whether two arguments, which used to be vectors of i32, have elements of the width.
	static bool HasElementsOfWidth(IRType type, int width) =>
		type.GetParam(1).IsVector && type.GetParam(1).ElementType.IsIntegerOf(width) && type.GetParam(2).IsVector && type.GetParam(2).ElementType.IsIntegerOf(width);

	/// Whether an intrinsic with the name exists that has another signature than func.
	static bool HasOldX86Signature(IRFunction func, StringView name)
	{
		let type = func.mValueType;
		let count = type.NumParams;
		if (name == "rdtscp") // Added in 8.0
			return count != 0;
		if (count == 0)
			return false;
		// These took vectors of floats.
		if (IsOneOf(name, "sse41.ptestc sse41.ptestz sse41.ptestnzc")) // Added in 3.2
			return type.GetParam(0) == type.mContext.GetVector(type.mContext.FloatType, 4);
		// Several blend and other instructions with masks used the wrong number of bits.
		if (IsOneOf(name, "sse41.insertps sse41.dppd sse41.dpps sse41.mpsadbw avx.dp.ps.256 avx2.mpsadbw")) // Added in 3.6
			return type.GetParam(count - 1).IsIntegerOf(32);
		if (IsOneOf(name, "avx512.mask.cmp.pd.128 avx512.mask.cmp.pd.256 avx512.mask.cmp.pd.512 avx512.mask.cmp.ps.128 avx512.mask.cmp.ps.256 avx512.mask.cmp.ps.512")) // Added in 7.0
			return !type.ReturnType.IsVector;
		// Added in 9.0
		if (IsOneOf(name, "avx512bf16.cvtne2ps2bf16.* avx512bf16.mask.cvtneps2bf16.128 avx512bf16.cvtneps2bf16.*"))
			return type.ReturnType.ScalarType.mKind != .BFloat;
		if ((count >= 3) && name.StartsWith("avx512bf16.dpbf16ps."))
			return type.GetParam(1).ScalarType.mKind != .BFloat;
		// Added in 21.1
		if ((count >= 3) && IsOneOf(name, "avx512.vpdpbusd.* avx512.vpdpbusds.* avx2.vpdpb* avx10.vpdpb*"))
			return !HasElementsOfWidth(type, 8);
		if ((count >= 3) && IsOneOf(name, "avx512.vpdpwssd.* avx512.vpdpwssds.* avx2.vpdpw* avx10.vpdpw*"))
			return !HasElementsOfWidth(type, 16);
		return (count == 2) && ((name == "xop.vfrcz.ss") || (name == "xop.vfrcz.sd")); // Added in 3.2
	}

	bool FindX86Upgrade(IRFunction func, StringView name, ref IRFunction replacement)
	{
		if (IsOldX86(name))
			return true;
		if (name == "seh.recoverfp")
		{
			replacement = Intrinsic.Get("llvm.eh.recoverfp").Declare(mModule);
			return true;
		}
		let type = func.mValueType;
		if (name.StartsWith("xop.vpermil2") && (type.NumParams > 2) && type.GetParam(2).IsFPOrFPVector) // Added in 3.9
		{
			let index = type.GetParam(2);
			let suffix = (index.ScalarSizeInBits == 64) ? "pd" : "ps";
			replacement = Replace(func, scope $"llvm.x86.xop.vpermil2{suffix}{(index.PrimitiveSizeInBits == 128) ? "" : ".256"}");
			return true;
		}
		// The new declaration gets the name of the old one.
		let current = scope String(func.Name);
		let intrinsic = Intrinsic.Lookup(current);
		if ((intrinsic == null) || (intrinsic.mName != current) || !HasOldX86Signature(func, name))
			return false;
		replacement = Replace(func, current);
		return true;
	}

	/// Changes a call of an intrinsic whose signature is another one now. False if this is none of X86's.
	bool UpgradeX86Call(CallBase call, IRFunction replacement)
	{
		let name = replacement.mIntrinsic.mName.Substring("llvm.x86.".Length);
		let builder = scope FoldingBuilder(call);
		let args = scope List<Value>();
		for (int i < call.mNumArgs)
			args.Add(call.GetOperand(i));
		let type = replacement.mValueType;
		CallBase result;
		if (name == "rdtscp")
		{
			if (args.IsEmpty)
				return false;
			result = builder.CreateCall(replacement, default);
			// The second result used to be stored.
			let data = builder.CreateExtractValue(result, (uint32)1);
			builder.CreateAlignedStore(data, args[0], 1);
			let counter = builder.CreateExtractValue(result, (uint32)0);
			result.TakeName(call);
			ReplaceCall(call, counter, false);
			return true;
		}
		if (name.StartsWith("xop.vfrcz.s"))
		{
			if (args.Count != 2)
				return false;
			args.RemoveAt(0);
		}
		if (args.Count != type.NumParams)
		{
			Unsupported(scope $"upgrading a call of '{call.Callee.Name}' with this signature");
			return true;
		}
		let numElements = call.mType.IsVector ? (int)call.mType.NumElements : 0;
		if (name.StartsWith("avx512.mask.cmp.p") || name.StartsWith("avx512bf16.cvtne") || name.StartsWith("avx512bf16.mask.cvtne"))
		{
			let isCompare = name.StartsWith("avx512.mask.cmp.p");
			let upgrade = scope X86CallUpgrade(this, call);
			if (isCompare)
				args[3] = upgrade.GetMaskVector(args[3], (int)args[0].mType.NumElements);
			else if (name.StartsWith("avx512bf16.mask."))
				args[1] = builder.CreateBitCast(args[1], type.GetParam(1));
			result = builder.CreateCall(replacement, args);
			let value = isCompare ? upgrade.ApplyMask(result, null) :
				builder.CreateBitCast(result, mContext.GetVector(mContext.GetInt(16), (uint64)numElements));
			result.TakeName(call);
			ReplaceCall(call, value, false);
			return true;
		}
		for (int i < args.Count)
		{
			let wanted = type.GetParam(i);
			if (args[i].mType == wanted)
				continue;
			if (wanted.IsIntegerOf(8) && args[i].mType.IsIntegerOf(32))
				args[i] = builder.CreateTrunc(args[i], wanted, "trunc");
			else if (args[i].mType.IsVector && (args[i].mType.PrimitiveSizeInBits == wanted.PrimitiveSizeInBits))
				args[i] = builder.CreateBitCast(args[i], wanted, name.StartsWith("sse41.ptest") ? "cast" : default(StringView));
			else
			{
				Unsupported(scope $"upgrading a call of '{call.Callee.Name}' with this signature");
				return true;
			}
		}
		ReplaceCall(call, builder.CreateCall(replacement, args));
		return true;
	}

	[Test]
	static void TestOldX86()
	{
		for (let name in StringView[?]("avx512.mask.add.ps.512", "avx512.maskz.pternlog.d.128", "avx512.kand.w", "sse2.pmaxs.w", "addcarry.u32", "avx2.pblendw"))
			Test.Assert(IsOldX86(name));
		// The groups are not mixed up: these are in others, or not old.
		for (let name in StringView[?]("avx512.mask.movntdqa", "avx512.add.ps.512", "avx512.maskz.add.ps.512", "avx.add.ss", "addcarry.32", "avx2.pblendvb"))
			Test.Assert(!IsOldX86(name));
	}
}

/// Changes one call of an intrinsic that has no single successor.
class X86CallUpgrade
{
	AutoUpgrade mOwner;
	CallBase mCall;
	Context mContext;
	FoldingBuilder mBuilder ~ delete _;
	/// After "llvm.x86.".
	StringView mName;

	/// For intrinsics with the arguments a, b, passthrough, mask. The second text has the names for 128, 256, and 512 bits.
	const (StringView mName, StringView mUnmasked)[?] cMasked = .(
		("pshuf.b.*", "ssse3.pshuf.b.128 avx2.pshuf.b avx512.pshuf.b.512"),
		("pmul.hr.sw.*", "ssse3.pmul.hr.sw.128 avx2.pmul.hr.sw avx512.pmul.hr.sw.512"),
		("pmulh.w.*", "sse2.pmulh.w avx2.pmulh.w avx512.pmulh.w.512"),
		("pmulhu.w.*", "sse2.pmulhu.w avx2.pmulhu.w avx512.pmulhu.w.512"),
		("pmaddw.d.*", "sse2.pmadd.wd avx2.pmadd.wd avx512.pmaddw.d.512"),
		("pmaddubs.w.*", "ssse3.pmadd.ub.sw.128 avx2.pmadd.ub.sw avx512.pmaddubs.w.512"),
		("packsswb.*", "sse2.packsswb.128 avx2.packsswb avx512.packsswb.512"),
		("packssdw.*", "sse2.packssdw.128 avx2.packssdw avx512.packssdw.512"),
		("packuswb.*", "sse2.packuswb.128 avx2.packuswb avx512.packuswb.512"),
		("packusdw.*", "sse41.packusdw avx2.packusdw avx512.packusdw.512"),
		("dbpsadbw.*", "avx512.dbpsadbw.128 avx512.dbpsadbw.256 avx512.dbpsadbw.512"),
		("pmultishift.qb.*", "avx512.pmultishift.qb.128 avx512.pmultishift.qb.256 avx512.pmultishift.qb.512"),
		("conflict.d*", "avx512.conflict.d.128 avx512.conflict.d.256 avx512.conflict.d.512"),
		("conflict.q*", "avx512.conflict.q.128 avx512.conflict.q.256 avx512.conflict.q.512"),
		("pavg.b*", "sse2.pavg.b avx2.pavg.b avx512.pavg.b.512"),
		("pavg.w*", "sse2.pavg.w avx2.pavg.w avx512.pavg.w.512"));

	public this(AutoUpgrade owner, CallBase call)
	{
		mOwner = owner;
		mCall = call;
		mContext = call.Context;
		mBuilder = new .(call);
		mName = call.Callee.Name;
		if (mName.StartsWith("llvm.x86."))
			mName.RemoveFromStart("llvm.x86.".Length);
	}

	/// The call is not one that any version of upstream had.
	void Unexpected()
	{
		if (mOwner.mError.IsEmpty)
			mOwner.mError.AppendF($"invalid use of intrinsic '{mCall.Callee.Name}'");
	}

	bool Is(StringView list) => AutoUpgrade.IsOneOf(mName, list);

	char8 NameAt(int index) => (index < mName.Length) ? mName[index] : '\0';

	Value Arg(int index)
	{
		if (index < mCall.mNumArgs)
			return mCall.GetOperand(index);
		Unexpected();
		return mContext.GetPoison(mCall.mType);
	}

	uint32 Immediate(int index)
	{
		if (let constant = Arg(index) as ConstantInt)
			return (.)constant.ZExtValue;
		Unexpected();
		return 0;
	}

	static int CountOf(IRType type) => (int)type.NumElements;

	/// Calls an intrinsic of X86. The types are those of its overloading.
	Value CallX86(StringView name, Span<IRType> types, params Span<Value> args)
	{
		let intrinsic = Intrinsic.Lookup(scope $"llvm.x86.{name}");
		if ((intrinsic == null) || !mOwner.mError.IsEmpty)
		{
			Unexpected();
			return mContext.GetPoison(mCall.mType);
		}
		let func = intrinsic.Declare(mOwner.mModule, params types);
		bool fits = args.Length == func.mValueType.NumParams;
		for (int i = 0; fits && (i < args.Length); i++)
			fits = args[i].mType == func.mValueType.GetParam(i);
		if (!fits)
		{
			Unexpected();
			return mContext.GetPoison(func.mValueType.ReturnType);
		}
		return mBuilder.CreateCall(func, args);
	}

	Value CallX86(StringView name, params Span<Value> args) => CallX86(name, Span<IRType>(), params args);

	Value CallGeneric(IntrinsicID id, IRType type, params Span<Value> args) => mBuilder.CreateIntrinsic(id, scope IRType[](type), args);

	// Masks

	/// The bits of an integer as a vector.
	public Value GetMaskVector(Value mask, int count)
	{
		if (!mask.mType.IsInteger || (mask.mType.PrimitiveSizeInBits < count))
		{
			Unexpected();
			return mContext.GetPoison(mContext.GetVector(mContext.Int1Type, (.)count));
		}
		let vector = mBuilder.CreateBitCast(mask, mContext.GetVector(mContext.Int1Type, (.)mask.mType.PrimitiveSizeInBits));
		// If we have less than 8 elements, then the starting mask was an i8 and we need to extract down to the right number of elements.
		return (count <= 4) ? mBuilder.CreateShuffleVector(vector, vector, scope int32[](0, 1, 2, 3)[0..<count], "extract") : vector;
	}

	static bool IsAllOnes(Value value) => (value is Constant) && ((Constant)value).IsAllOnesValue;

	Value Select(Value mask, Value a, Value b)
	{
		// If the mask is all ones just emit the first operation.
		if (IsAllOnes(mask))
			return a;
		if (!a.mType.IsVector || (a.mType != b.mType))
		{
			Unexpected();
			return a;
		}
		return mBuilder.CreateSelect(GetMaskVector(mask, CountOf(a.mType)), a, b);
	}

	/// The argument is the value where the mask, which is the next argument, has no bit.
	Value Masked(Value value, int argument) => Select(Arg(argument + 1), value, Arg(argument));

	Value MaskedIf(bool isMasked, Value value, int argument) => isMasked ? Masked(value, argument) : value;

	Value SelectScalar(Value mask, Value a, Value b)
	{
		if (IsAllOnes(mask))
			return a;
		if (!mask.mType.IsInteger)
		{
			Unexpected();
			return a;
		}
		let vector = mBuilder.CreateBitCast(mask, mContext.GetVector(mContext.Int1Type, (.)mask.mType.PrimitiveSizeInBits));
		return mBuilder.CreateSelect(mBuilder.CreateExtractElement(vector, (uint64)0), a, b);
	}

	/// Clears the elements of a vector of i1 that have no bit in the mask, if there is one, and makes an integer of at least 8 bits.
	public Value ApplyMask(Value vector, Value mask)
	{
		var result = vector;
		let count = CountOf(vector.mType);
		if ((mask != null) && !IsAllOnes(mask))
			result = mBuilder.CreateAnd(result, GetMaskVector(mask, count));
		if (count < 8)
		{
			int32[8] indices = ?;
			for (int i < 8)
				indices[i] = (.)((i < count) ? i : count + i % count);
			result = mBuilder.CreateShuffleVector(result, mContext.GetNull(result.mType), indices);
		}
		return mBuilder.CreateBitCast(result, mContext.GetInt(Math.Max(count, 8)));
	}

	Value Compare(uint32 condition, bool isSigned)
	{
		let a = Arg(0);
		let type = a.mType.WithScalarType(mContext.Int1Type);
		Value result;
		switch (condition)
		{
		case 0: result = mBuilder.CreateICmp(.IEQ, a, Arg(1));
		case 1: result = mBuilder.CreateICmp(isSigned ? .ISLT : .IULT, a, Arg(1));
		case 2: result = mBuilder.CreateICmp(isSigned ? .ISLE : .IULE, a, Arg(1));
		case 3: result = mContext.GetNull(type);
		case 4: result = mBuilder.CreateICmp(.INE, a, Arg(1));
		case 5: result = mBuilder.CreateICmp(isSigned ? .ISGE : .IUGE, a, Arg(1));
		case 6: result = mBuilder.CreateICmp(isSigned ? .ISGT : .IUGT, a, Arg(1));
		case 7: result = mContext.GetAllOnes(type);
		default:
			Unexpected();
			return a;
		}
		return ApplyMask(result, Arg(mCall.mNumArgs - 1));
	}

	// Shuffles

	Value Shuffle(Value a, Value b, int count, delegate int(int index) getSource)
	{
		let mask = scope int32[count];
		for (int i < count)
			mask[i] = (.)getSource(i);
		return mBuilder.CreateShuffleVector(a, b, mask);
	}

	/// Shifts the bytes in each group of 128 bits. The shift is in bytes.
	Value ShiftBytes(Value value, uint32 shift, bool isLeft)
	{
		let type = value.mType;
		let count = CountOf(type) * 8;
		let bytes = mContext.GetVector(mContext.Int8Type, (.)count);
		let source = mBuilder.CreateBitCast(value, bytes, "cast");
		Value result = mContext.GetNull(bytes);
		if (shift < 16)
		{
			if (isLeft)
			{
				result = Shuffle(result, source, count, scope (i) =>
					{
						let index = count + (i & 15) - (int)shift;
						// Past the end of the lane, take it from the other operand.
						return ((index < count) ? index - (count - 16) : index) + (i & ~15);
					});
			}
			else
			{
				result = Shuffle(source, result, count, scope (i) =>
					{
						let index = (i & 15) + (int)shift;
						return ((index >= 16) ? index + (count - 16) : index) + (i & ~15);
					});
			}
		}
		return mBuilder.CreateBitCast(result, type, "cast");
	}

	/// palignr shifts bytes in lanes and takes large numbers, valign shifts elements and masks the number.
	Value AlignRight(bool isVAlign)
	{
		var high = Arg(0);
		var low = Arg(1);
		let zero = mContext.GetNull(high.mType);
		let count = CountOf(high.mType);
		var shift = Immediate(2);
		if (isVAlign)
			shift &= (uint32)count - 1;
		// If palignr is shifting the pair of vectors more than the size of two lanes, emit zero.
		if (shift >= 32)
			return zero;
		// If palignr is shifting the pair of input vectors more than one lane, but less than two lanes, convert to shifting in zeroes.
		if (shift > 16)
		{
			shift -= 16;
			low = high;
			high = zero;
		}
		let indices = scope int32[count];
		for (int i < count)
		{
			let index = (int)shift + (i & 15);
			indices[i] = (.)(((!isVAlign && (index >= 16)) ? index + (count - 16) : index) + (i & ~15));
		}
		return Masked(mBuilder.CreateShuffleVector(low, high, indices, "palignr"), 3);
	}

	/// For values that are not vectors of a size X86 has, an error comes later.
	Value UpgradeShuffle()
	{
		let type = mCall.mType;
		let count = CountOf(type);
		let laneCount = type.IsVector ? Math.Max(128 / Math.Max(type.ScalarSizeInBits, 1), 1) : 1;
		let numArgs = mCall.mNumArgs;
		if (Is("sse41.pmovsx* sse41.pmovzx* avx2.pmovsx* avx2.pmovzx* avx512.mask.pmovsx* avx512.mask.pmovzx*"))
		{
			let low = Shuffle(Arg(0), null, count, scope (i) => i);
			let extended = mName.Contains("pmovsx") ? mBuilder.CreateSExt(low, type) : mBuilder.CreateZExt(low, type);
			return MaskedIf(numArgs == 3, extended, 1);
		}
		if (Is("avx512.mask.shuf.i* avx512.mask.shuf.f*"))
		{
			let immediate = Immediate(2);
			let numLanes = type.PrimitiveSizeInBits / 128;
			let result = Shuffle(Arg(0), Arg(1), count, scope (i) =>
				{
					let lane = i / laneCount;
					let source = (int)(immediate >> (lane * (numLanes / 2))) & (numLanes - 1);
					// The upper half comes from the other source.
					return ((lane >= numLanes / 2) ? source + numLanes : source) * laneCount + i % laneCount;
				});
			return Masked(result, 3);
		}
		if (Is("avx512.mask.broadcastf* avx512.mask.broadcasti*"))
		{
			let sourceCount = CountOf(Arg(0).mType);
			return Masked(Shuffle(Arg(0), Arg(0), count, scope (i) => i % sourceCount), 1);
		}
		if (Is("avx2.pbroadcast* avx2.vbroadcast* avx512.pbroadcast* avx512.mask.broadcast.s*"))
			return MaskedIf(numArgs == 3, Shuffle(Arg(0), null, count, scope (i) => 0), 1);
		if (Is("avx512.mask.palignr.*"))
			return AlignRight(false);
		if (Is("avx512.mask.valign.*"))
			return AlignRight(true);
		// The shift was in bits once.
		if (Is("sse2.psll.dq avx2.psll.dq"))
			return ShiftBytes(Arg(0), Immediate(1) / 8, true);
		if (Is("sse2.psrl.dq avx2.psrl.dq"))
			return ShiftBytes(Arg(0), Immediate(1) / 8, false);
		if (Is("sse2.psll.dq.bs avx2.psll.dq.bs avx512.psll.dq.512"))
			return ShiftBytes(Arg(0), Immediate(1), true);
		if (Is("sse2.psrl.dq.bs avx2.psrl.dq.bs avx512.psrl.dq.512"))
			return ShiftBytes(Arg(0), Immediate(1), false);
		if (Is("sse41.pblendw sse41.blendp* avx.blend.p* avx2.pblendw avx2.pblendd.*"))
		{
			let immediate = Immediate(2);
			return Shuffle(Arg(0), Arg(1), count, scope (i) => (((immediate >> (i % 8)) & 1) != 0) ? i + count : i);
		}
		if (Is("avx.vinsertf128.* avx2.vinserti128 avx512.mask.insert*"))
		{
			let part = Arg(1);
			let partCount = Math.Max(CountOf(part.mType), 1);
			// Mask off the high bits of the immediate value; hardware ignores those.
			let start = ((int)Immediate(2) % Math.Max(count / partCount, 1)) * partCount;
			// Extend the second operand into a vector the size of the destination, and insert that into the first operand.
			let wide = Shuffle(part, null, count, scope (i) => Math.Min(i, partCount));
			let result = Shuffle(Arg(0), wide, count, scope (i) => ((i >= start) && (i < start + partCount)) ? i - start + count : i);
			return MaskedIf(numArgs == 5, result, 3);
		}
		if (Is("avx.vextractf128.* avx2.vextracti128 avx512.mask.vextract*"))
		{
			let part = (int)Immediate(1) % Math.Max(CountOf(Arg(0).mType) / Math.Max(count, 1), 1);
			return MaskedIf(numArgs == 4, Shuffle(Arg(0), Arg(0), count, scope (i) => i + part * count), 2);
		}
		if (Is("avx512.mask.perm.df.* avx512.mask.perm.di.*"))
		{
			let immediate = Immediate(1);
			return MaskedIf(numArgs == 4, Shuffle(Arg(0), Arg(0), count, scope (i) => (i & ~3) + (int)((immediate >> (2 * (i & 3))) & 3)), 2);
		}
		if (Is("avx.vperm2f128.* avx2.vperm2i128"))
		{
			// The immediate permute control byte looks like this:
			//    [1:0] - select 128 bits from sources for low half of destination
			//    [2]   - ignore
			//    [3]   - zero low half of destination
			//    [5:4] - select 128 bits from sources for high half of destination
			//    [6]   - ignore
			//    [7]   - zero high half of destination
			let immediate = Immediate(2);
			let half = count / 2;
			let low = ((immediate & 0x08) != 0) ? mContext.GetNull(type) : ((immediate & 0x02) != 0) ? Arg(1) : Arg(0);
			let high = ((immediate & 0x80) != 0) ? mContext.GetNull(type) : ((immediate & 0x20) != 0) ? Arg(1) : Arg(0);
			let lowStart = ((immediate & 0x01) != 0) ? half : 0;
			let highStart = ((immediate & 0x10) != 0) ? half : 0;
			return Shuffle(low, high, count, scope (i) => (i < half) ? lowStart + i : count + highStart + i - half);
		}
		if (Is("avx.vpermil.* sse2.pshuf.d avx512.mask.vpermil.p* avx512.mask.pshuf.d.*"))
		{
			let immediate = Immediate(1);
			// The size of each index in the immediate.
			let indexSize = 64 / Math.Max(type.ScalarSizeInBits, 1);
			let indexMask = (1 << indexSize) - 1;
			// Lookup the bits for this element, wrapping around the immediate every 8-bits. Elements are grouped into sets of 2 or 4 elements so we need
			// to offset by the first index of each group.
			let result = Shuffle(Arg(0), Arg(0), count, scope (i) => ((int)(immediate >> ((i * indexSize) % 8)) & indexMask) | (i & ~indexMask));
			return MaskedIf(numArgs == 4, result, 2);
		}
		if (Is("sse2.pshufl.w avx512.mask.pshufl.w.* sse2.pshufh.w avx512.mask.pshufh.w.*"))
		{
			let immediate = Immediate(1);
			// Either the lower or the upper four elements of eight are shuffled.
			let changed = mName.Contains("pshufl") ? 0 : 4;
			let result = Shuffle(Arg(0), Arg(0), count, scope (i) => ((i & 4) == changed) ? (int)((immediate >> (2 * (i & 3))) & 3) + (i & ~3) : i);
			return MaskedIf(numArgs == 4, result, 2);
		}
		if (Is("avx512.mask.shuf.p*"))
		{
			let immediate = Immediate(2);
			let half = laneCount / 2;
			let result = Shuffle(Arg(0), Arg(1), count, scope (i) =>
				{
					// If we are half way through the lane switch to the other source.
					let start = i - (i % laneCount) + (((i % laneCount) >= half) ? count : 0);
					// Now select the specific element, wrapping around the immediate every 8-bits.
					return start + ((int)(immediate >> ((i * half) % 8)) & ((1 << half) - 1));
				});
			return Masked(result, 3);
		}
		if (Is("avx512.mask.movddup* avx512.mask.movshdup* avx512.mask.movsldup*"))
		{
			let offset = mName.StartsWith("avx512.mask.movshdup.") ? 1 : 0;
			return Masked(Shuffle(Arg(0), Arg(0), count, scope (i) => (i & ~1) + offset), 1);
		}
		if (Is("avx512.mask.punpckl* avx512.mask.unpckl.* avx512.mask.punpckh* avx512.mask.unpckh.*"))
		{
			let start = mName.Contains("unpckl") ? 0 : laneCount / 2;
			return Masked(Shuffle(Arg(0), Arg(1), count, scope (i) => start + i - i % laneCount + (i % laneCount) / 2 + count * (i % 2)), 2);
		}
		return null;
	}

	// Memory

	static uint64 BytesOf(IRType type) => (.)(type.PrimitiveSizeInBits / 8);

	MemoryInst SetNonTemporal(MemoryInst inst)
	{
		inst.SetMetadata((.)MDKind.NonTemporal, mContext.GetTuple(mContext.GetValueMetadata(mBuilder.GetInt32((uint64)1))));
		return inst;
	}

	void MaskedStore(Value mask, bool isAligned)
	{
		let data = Arg(1);
		let align = isAligned ? BytesOf(data.mType) : 1;
		if (IsAllOnes(mask))
			mBuilder.CreateAlignedStore(data, Arg(0), align);
		else
			mBuilder.CreateMaskedStore(data, Arg(0), align, GetMaskVector(mask, CountOf(data.mType)));
	}

	Value MaskedLoad(bool isAligned)
	{
		let type = Arg(1).mType;
		let align = isAligned ? BytesOf(type) : 1;
		if (IsAllOnes(Arg(2)))
			return mBuilder.CreateAlignedLoad(type, Arg(0), align);
		return mBuilder.CreateMaskedLoad(type, Arg(0), align, GetMaskVector(Arg(2), CountOf(type)), Arg(1));
	}

	/// For stores, which have no result. False if the call is something else.
	bool UpgradeStore()
	{
		if (Is("sse4a.movnt.*"))
		{
			// Nontemporal (unaligned) store of the 0'th element of the float/double vector.
			let element = mBuilder.CreateExtractElement(Arg(1), (uint64)0, "extractelement");
			SetNonTemporal(mBuilder.CreateAlignedStore(element, Arg(0), 1));
		}
		else if (Is("avx.movnt.* avx512.storent.*"))
			SetNonTemporal(mBuilder.CreateAlignedStore(Arg(1), Arg(0), BytesOf(Arg(1).mType)));
		else if (Is("sse2.storel.dq"))
		{
			let vector = mBuilder.CreateBitCast(Arg(1), mContext.GetVector(mContext.Int64Type, 2), "cast");
			mBuilder.CreateAlignedStore(mBuilder.CreateExtractElement(vector, (uint64)0), Arg(0), 1);
		}
		else if (Is("sse.storeu.* sse2.storeu.* avx.storeu.*"))
			mBuilder.CreateAlignedStore(Arg(1), Arg(0), 1);
		else if (Is("avx512.mask.store.ss"))
			MaskedStore(mBuilder.CreateAnd(Arg(2), mBuilder.GetInt8(1)), false);
		else if (Is("avx512.mask.store*"))
			MaskedStore(Arg(2), !Is("avx512.mask.storeu*"));
		else
			return false;
		return true;
	}

	Value UpgradeLoad()
	{
		let type = mCall.mType;
		if (Is("avx512.mask.load*"))
			return MaskedLoad(!Is("avx512.mask.loadu*"));
		if (Is("avx512.mask.expand.load.*"))
			return CallGeneric(.MaskedExpandload, type, Arg(0), GetMaskVector(Arg(2), CountOf(type)), Arg(1));
		if (Is("avx512.mask.compress.store.*"))
		{
			let data = Arg(1);
			return CallGeneric(.MaskedCompressstore, data.mType, data, Arg(0), GetMaskVector(Arg(2), CountOf(data.mType)));
		}
		if (Is("avx512.mask.compress.* avx512.mask.expand.*"))
		{
			let mask = GetMaskVector(Arg(2), CountOf(type));
			return CallX86(Is("avx512.mask.compress.*") ? "avx512.mask.compress" : "avx512.mask.expand", scope IRType[](type), Arg(0), Arg(1), mask);
		}
		if (Is("avx.vbroadcast.s* avx512.vbroadcast.s*"))
		{
			// Replace broadcasts with a series of insertelements.
			let load = mBuilder.CreateLoad(type.ElementType, Arg(0));
			Value result = mContext.GetPoison(type);
			for (int i < CountOf(type))
				result = mBuilder.CreateInsertElement(result, load, mBuilder.GetInt32((uint64)i));
			return result;
		}
		if (Is("avx.vbroadcastf128* avx2.vbroadcasti128"))
		{
			// Replace vbroadcastf128/vbroadcasti128 with a vector load+shuffle.
			let count = 128 / Math.Max(type.ScalarSizeInBits, 1);
			let load = mBuilder.CreateAlignedLoad(mContext.GetVector(type.ElementType, (.)count), Arg(0), 1);
			return Shuffle(load, null, (count == 2) ? 4 : 8, scope (i) => (count == 2) ? i & 1 : i & 3);
		}
		if (mName.EndsWith(".movntdqa"))
			return SetNonTemporal(mBuilder.CreateAlignedLoad(type, Arg(0), BytesOf(type)));
		return null;
	}

	// Comparisons and operations on masks

	/// The condition that the name of a vpcom intrinsic of XOP ends with, or the argument has.
	uint32 GetVPComCondition()
	{
		if (mCall.mNumArgs == 3)
			return Immediate(2);
		let rest = mName.Substring("xop.vpcom".Length);
		uint32 index = 0;
		for (let condition in StringView[?]("lt", "le", "gt", "ge", "eq", "ne", "false", "true"))
		{
			if (rest.StartsWith(condition))
				return index;
			index++;
		}
		return 8;
	}

	Value UpgradeVPCom()
	{
		let type = mCall.mType;
		if (!mName.EndsWith('b') && !mName.EndsWith('w') && !mName.EndsWith('d') && !mName.EndsWith('q'))
			Unexpected();
		let isSigned = !(mName.EndsWith("ub") || mName.EndsWith("uw") || mName.EndsWith("ud") || mName.EndsWith("uq"));
		CmpPredicate predicate;
		switch (GetVPComCondition())
		{
		case 0: predicate = isSigned ? .ISLT : .IULT;
		case 1: predicate = isSigned ? .ISLE : .IULE;
		case 2: predicate = isSigned ? .ISGT : .IUGT;
		case 3: predicate = isSigned ? .ISGE : .IUGE;
		case 4: predicate = .IEQ;
		case 5: predicate = .INE;
		case 6: return mContext.GetNull(type);
		case 7: return mContext.GetAllOnes(type);
		default:
			Unexpected();
			return mContext.GetPoison(type);
		}
		return mBuilder.CreateSExt(mBuilder.CreateICmp(predicate, Arg(0), Arg(1)), type);
	}

	Value UpgradeCompare()
	{
		let type = mCall.mType;
		if (Is("sse2.pcmp* avx2.pcmp*"))
			return mBuilder.CreateSExt(mBuilder.CreateICmp((NameAt(9) == 'e') ? .IEQ : .ISGT, Arg(0), Arg(1)), type, "");
		if (Is("avx512.ptestm* avx512.ptestnm*"))
		{
			let bits = mBuilder.CreateAnd(Arg(0), Arg(1));
			return ApplyMask(mBuilder.CreateICmp(Is("avx512.ptestm*") ? .INE : .IEQ, bits, mContext.GetNull(bits.mType)), Arg(2));
		}
		if (Is("avx512.mask.pcmp*"))
			return Compare((NameAt(16) == 'e') ? 0 : 6, true);
		if (Is("avx512.mask.vpshufbitqmb.*"))
			return ApplyMask(CallX86(scope $"avx512.vpshufbitqmb.{Arg(0).mType.PrimitiveSizeInBits}", Arg(0), Arg(1)), Arg(2));
		if (Is("avx512.mask.fpclass.p*"))
			return ApplyMask(CallX86(scope $"avx512.fpclass.{FloatSuffix(Arg(0).mType)}.{Arg(0).mType.PrimitiveSizeInBits}", Arg(0), Arg(1)), Arg(2));
		if (Is("avx512.cmp.p*"))
		{
			let args = scope List<Value>();
			for (int i < mCall.mNumArgs)
				args.Add(Arg(i));
			let width = Arg(0).mType.PrimitiveSizeInBits;
			// The mask comes before the rounding mode, which only the largest vectors have.
			args.Insert((width == 512) ? args.Count - 1 : args.Count, mContext.GetAllOnes(type));
			return CallX86(scope $"avx512.mask.cmp.{FloatSuffix(Arg(0).mType)}.{width}", params args);
		}
		if (Is("avx512.mask.cmp.*"))
			return Compare(Immediate(2), true);
		if (Is("avx512.mask.ucmp.*"))
			return Compare(Immediate(2), false);
		if (Is("avx512.cvtb2mask.* avx512.cvtw2mask.* avx512.cvtd2mask.* avx512.cvtq2mask.*"))
			return ApplyMask(mBuilder.CreateICmp(.ISLT, Arg(0), mContext.GetNull(Arg(0).mType)), null);
		if (Is("xop.vpcom*"))
			return UpgradeVPCom();
		if (Is("avx512.cvtmask2*"))
			return mBuilder.CreateSExt(GetMaskVector(Arg(0), CountOf(type)), type, "vpmovm2");
		return null;
	}

	Value UpgradeMaskOperation()
	{
		let type = mCall.mType;
		if (Is("avx512.kunpck*"))
		{
			let count = type.ScalarSizeInBits;
			let high = GetMaskVector(Arg(0), count);
			let low = GetMaskVector(Arg(1), count);
			// First extract half of each vector. This gives better codegen than doing it in a single shuffle.
			let highHalf = Shuffle(high, high, count / 2, scope (i) => i);
			let lowHalf = Shuffle(low, low, count / 2, scope (i) => i);
			// NOTE: Operands have to be swapped to match intrinsic definition.
			return mBuilder.CreateBitCast(Shuffle(lowHalf, highHalf, count, scope (i) => i), type);
		}
		if (Is("avx512.knot.w"))
			return mBuilder.CreateBitCast(mBuilder.CreateNot(GetMaskVector(Arg(0), 16)), type);
		if (!Is("avx512.kand.w avx512.kandn.w avx512.kor.w avx512.kxor.w avx512.kxnor.w avx512.kortestz.w avx512.kortestc.w"))
			return null;
		var a = GetMaskVector(Arg(0), 16);
		let b = GetMaskVector(Arg(1), 16);
		if (Is("avx512.kandn.w avx512.kxnor.w"))
			a = mBuilder.CreateNot(a);
		let result = Is("avx512.kand*") ? mBuilder.CreateAnd(a, b) : Is("avx512.kor*") ? mBuilder.CreateOr(a, b) : mBuilder.CreateXor(a, b);
		if (!Is("avx512.kortest*"))
			return mBuilder.CreateBitCast(result, type);
		let int16 = mContext.GetInt(16);
		let bits = mBuilder.CreateBitCast(result, int16);
		return mBuilder.CreateZExt(mBuilder.CreateICmpEQ(bits, Is("avx512.kortestc.w") ? mContext.GetAllOnes(int16) : mContext.GetNull(int16)), mContext.Int32Type);
	}

	// Arithmetic

	static StringView FloatSuffix(IRType type) => (type.ScalarSizeInBits == 32) ? "ps" : (type.ScalarSizeInBits == 64) ? "pd" : "?";

	/// The arguments may be followed by a passthrough value and a mask.
	Value Binary(IntrinsicID id) => MaskedIf(mCall.mNumArgs == 4, CallGeneric(id, mCall.mType, Arg(0), Arg(1)), 2);

	/// The amount as a vector. Funnel shifts treat it as modulo and types are all power-of-2 so we only care about the lowest log2 bits anyway.
	Value GetShiftAmount(int argument)
	{
		let type = mCall.mType;
		let amount = Arg(argument);
		if (amount.mType == type)
			return amount;
		if (!amount.mType.IsInteger || !type.IsFixedVector)
		{
			Unexpected();
			return mContext.GetPoison(type);
		}
		return mBuilder.CreateVectorSplat(CountOf(type), mBuilder.CreateIntCast(amount, type.ScalarType, false));
	}

	Value Rotate(bool isRight)
	{
		let result = CallGeneric(isRight ? .Fshr : .Fshl, mCall.mType, Arg(0), Arg(0), GetShiftAmount(1));
		return MaskedIf(mCall.mNumArgs == 4, result, 2);
	}

	Value ConcatShift(bool isRight, bool isZeroMasked)
	{
		let type = mCall.mType;
		let numArgs = mCall.mNumArgs;
		let result = CallGeneric(isRight ? .Fshr : .Fshl, type, Arg(isRight ? 1 : 0), Arg(isRight ? 0 : 1), GetShiftAmount(2));
		if (numArgs < 4)
			return result;
		return Select(Arg(numArgs - 1), result, (numArgs == 5) ? Arg(3) : isZeroMasked ? mContext.GetNull(type) : Arg(0));
	}

	Value MultiplyDoublewords(bool isSigned)
	{
		let type = mCall.mType;
		// Arguments have a vXi32 type so cast to vXi64.
		var a = mBuilder.CreateBitCast(Arg(0), type);
		var b = mBuilder.CreateBitCast(Arg(1), type);
		if (isSigned)
		{
			// Shift left then arithmetic shift right.
			let amount = mContext.GetInt(type, (uint64)32);
			a = mBuilder.CreateAShr(mBuilder.CreateShl(a, amount), amount);
			b = mBuilder.CreateAShr(mBuilder.CreateShl(b, amount), amount);
		}
		else
		{
			// Clear the upper bits.
			let mask = mContext.GetInt(type, (uint64)0xFFFFFFFF);
			a = mBuilder.CreateAnd(a, mask);
			b = mBuilder.CreateAnd(b, mask);
		}
		return MaskedIf(mCall.mNumArgs == 4, mBuilder.CreateMul(a, b), 2);
	}

	/// The kind is psll, psrl, or psra.
	Value MaskedShift(StringView kind)
	{
		let isImmediate = (NameAt(16) == 'i') || (NameAt(18) == 'i');
		let isVariable = NameAt(16) == 'v';
		let size = (NameAt(16) == '.') ? NameAt(17) : (NameAt(17) == '.') ? NameAt(18) : (NameAt(18) == '.') ? NameAt(19) : NameAt(20);
		let isArithmetic = kind == "psra";
		let name = scope String();
		if (isVariable && (NameAt(17) != '.'))
		{
			switch ((size, NameAt(17)))
			{
			case ('d', '2'): name.AppendF($"avx2.{kind}v.q"); // avx512.mask.psllv2.di
			case ('d', '4'): name.AppendF($"avx2.{kind}v.q.256"); // avx512.mask.psllv4.di
			case ('s', '4'): name.AppendF($"avx2.{kind}v.d"); // avx512.mask.psllv4.si
			case ('s', '8'): name.AppendF($"avx2.{kind}v.d.256"); // avx512.mask.psllv8.si
			case ('h', '8'): name.AppendF($"avx512.{kind}v.w.128"); // avx512.mask.psllv8.hi
			case ('h', '1'): name.AppendF($"avx512.{kind}v.w.256"); // avx512.mask.psllv16.hi
			default:
				if ((NameAt(17) == '3') && (NameAt(18) == '2')) // avx512.mask.psllv32hi
					name.AppendF($"avx512.{kind}v.w.512");
			}
		}
		else
		{
			let width = mName.EndsWith(".128") ? 128 : mName.EndsWith(".256") ? 256 : 512;
			// Only some sizes have arithmetic shifts of 64-bit elements or shifts by variable amounts under these names.
			let hasVariable = ((width == 512) && (size != 'w')) || (isArithmetic && (size == 'q'));
			let suffix = isImmediate ? "i" : (isVariable && hasVariable) ? "v" : "";
			if ((width == 512) || (isArithmetic && (size == 'q')))
				name.AppendF($"avx512.{kind}{suffix}.{size}.{width}");
			else
				name.AppendF($"{(width == 128) ? "sse2" : "avx2"}.{kind}{suffix}.{size}");
		}
		return Masked(CallX86(name, Arg(0), Arg(1)), 2);
	}

	/// An operation on floats that the largest vectors have as an intrinsic with a rounding mode.
	Value MaskedFloatOperation(StringView name, Opcode opcode)
	{
		let result = mName.EndsWith(".512") ? CallX86(scope $"avx512.{name}.{(NameAt(17) == 's') ? "ps" : "pd"}.512", Arg(0), Arg(1), Arg(4)) :
			mBuilder.CreateBinOp(opcode, Arg(0), Arg(1));
		return Masked(result, 2);
	}

	Value MaskedBitOperation(Opcode opcode, bool isNot)
	{
		let type = mCall.mType;
		if (!type.IsVector)
		{
			Unexpected();
			return mContext.GetPoison(type);
		}
		let integers = IRType.IntegerVector(type);
		// The second operand comes first, as in upstream's binaries: the order of these calls is up to the C++ compiler.
		Value a = null, b = null;
		if (isNot)
			a = mBuilder.CreateNot(mBuilder.CreateBitCast(Arg(0), integers));
		b = mBuilder.CreateBitCast(Arg(1), integers);
		if (!isNot)
			a = mBuilder.CreateBitCast(Arg(0), integers);
		return Masked(mBuilder.CreateBitCast(mBuilder.Binary(opcode, a, b), type), 2);
	}

	/// Changes the first elements only, and takes the others from the first argument.
	Value InsertFirst(Value element, Value vector) => mBuilder.CreateInsertElement(vector, element, (uint64)0);
	Value ExtractFirst(Value vector) => mBuilder.CreateExtractElement(vector, (uint64)0);

	Value UpgradeArithmetic()
	{
		let type = mCall.mType;
		if (Is("sse.sqrt.ss sse2.sqrt.sd"))
		{
			let element = ExtractFirst(Arg(0));
			return InsertFirst(CallGeneric(.Sqrt, element.mType, element), Arg(0));
		}
		if (Is("avx.sqrt.p* sse2.sqrt.p* sse.sqrt.p*"))
			return CallGeneric(.Sqrt, type, Arg(0));
		if (Is("avx512.mask.sqrt.p*"))
		{
			let result = HasRounding(3) ? CallX86(scope $"avx512.sqrt.{(NameAt(18) == 's') ? "ps" : "pd"}.512", Arg(0), Arg(3)) : CallGeneric(.Sqrt, type, Arg(0));
			return Masked(result, 1);
		}
		if (Is("sse.add.ss sse2.add.sd sse.sub.ss sse2.sub.sd sse.mul.ss sse2.mul.sd sse.div.ss sse2.div.sd"))
		{
			let zero = mBuilder.GetInt32((uint64)0);
			let a = mBuilder.CreateExtractElement(Arg(0), zero);
			let b = mBuilder.CreateExtractElement(Arg(1), zero);
			let opcode = mName.Contains(".add.") ? Opcode.FAdd : mName.Contains(".sub.") ? Opcode.FSub : mName.Contains(".mul.") ? Opcode.FMul : Opcode.FDiv;
			return mBuilder.CreateInsertElement(Arg(0), mBuilder.CreateBinOp(opcode, a, b), zero);
		}
		if (Is("ssse3.pabs.b.128 ssse3.pabs.w.128 ssse3.pabs.d.128 avx2.pabs* avx512.mask.pabs*"))
			return MaskedIf(mCall.mNumArgs == 3, CallGeneric(.Abs, type, Arg(0), mContext.GetBool(false)), 1);
		if (Is("sse41.pmaxsb sse2.pmaxs.w sse41.pmaxsd avx2.pmaxs* avx512.mask.pmaxs*"))
			return Binary(.Smax);
		if (Is("sse2.pmaxu.b sse41.pmaxuw sse41.pmaxud avx2.pmaxu* avx512.mask.pmaxu*"))
			return Binary(.Umax);
		if (Is("sse41.pminsb sse2.pmins.w sse41.pminsd avx2.pmins* avx512.mask.pmins*"))
			return Binary(.Smin);
		if (Is("sse2.pminu.b sse41.pminuw sse41.pminud avx2.pminu* avx512.mask.pminu*"))
			return Binary(.Umin);
		if (Is("sse2.pmulu.dq avx2.pmulu.dq avx512.pmulu.dq.512 avx512.mask.pmulu.dq.*"))
			return MultiplyDoublewords(false);
		if (Is("sse41.pmuldq avx2.pmul.dq avx512.pmul.dq.512 avx512.mask.pmul.dq.*"))
			return MultiplyDoublewords(true);
		if (Is("sse2.padds.* avx2.padds.* avx512.padds.* avx512.mask.padds.*"))
			return Binary(.SaddSat);
		if (Is("sse2.psubs.* avx2.psubs.* avx512.psubs.* avx512.mask.psubs.*"))
			return Binary(.SsubSat);
		if (Is("sse2.paddus.* avx2.paddus.* avx512.mask.paddus.*"))
			return Binary(.UaddSat);
		if (Is("sse2.psubus.* avx2.psubus.* avx512.mask.psubus.*"))
			return Binary(.UsubSat);
		if (Is("xop.vpcmov*"))
		{
			let other = mBuilder.CreateNot(Arg(2));
			let a = mBuilder.CreateAnd(Arg(0), Arg(2));
			return mBuilder.CreateOr(a, mBuilder.CreateAnd(Arg(1), other));
		}
		if (Is("xop.vprot* avx512.prol* avx512.mask.prol*"))
			return Rotate(false);
		if (Is("avx512.pror* avx512.mask.pror*"))
			return Rotate(true);
		if (Is("avx512.vpshld.* avx512.mask.vpshld* avx512.maskz.vpshld*"))
			return ConcatShift(false, NameAt(11) == 'z');
		if (Is("avx512.vpshrd.* avx512.mask.vpshrd* avx512.maskz.vpshrd*"))
			return ConcatShift(true, NameAt(11) == 'z');
		if (Is("sse42.crc32.64.8"))
			return mBuilder.CreateZExt(CallX86("sse42.crc32.32.8", mBuilder.CreateTrunc(Arg(0), mContext.Int32Type), Arg(1)), type, "");
		if (Is("avx512.mask.and.* avx512.mask.pand.*"))
			return MaskedBitOperation(.And, false);
		if (Is("avx512.mask.andn.* avx512.mask.pandn.*"))
			return MaskedBitOperation(.And, true);
		if (Is("avx512.mask.or.* avx512.mask.por.*"))
			return MaskedBitOperation(.Or, false);
		if (Is("avx512.mask.xor.* avx512.mask.pxor.*"))
			return MaskedBitOperation(.Xor, false);
		if (Is("avx512.mask.padd.*"))
			return Masked(mBuilder.CreateAdd(Arg(0), Arg(1)), 2);
		if (Is("avx512.mask.psub.*"))
			return Masked(mBuilder.CreateSub(Arg(0), Arg(1)), 2);
		if (Is("avx512.mask.pmull.*"))
			return Masked(mBuilder.CreateMul(Arg(0), Arg(1)), 2);
		if (Is("avx512.mask.add.p*"))
			return MaskedFloatOperation("add", .FAdd);
		if (Is("avx512.mask.div.p*"))
			return MaskedFloatOperation("div", .FDiv);
		if (Is("avx512.mask.mul.p*"))
			return MaskedFloatOperation("mul", .FMul);
		if (Is("avx512.mask.sub.p*"))
			return MaskedFloatOperation("sub", .FSub);
		if (Is("avx512.mask.max.ps.512 avx512.mask.max.pd.512 avx512.mask.min.ps.512 avx512.mask.min.pd.512"))
			return Masked(CallX86(scope $"avx512.{mName.Substring("avx512.mask.".Length)}", Arg(0), Arg(1), Arg(4)), 2);
		if (Is("avx512.mask.lzcnt.*"))
			return Masked(CallGeneric(.Ctlz, type, Arg(0), mContext.GetBool(false)), 1);
		if (Is("avx512.mask.psll* avx512.mask.psrl* avx512.mask.psra*"))
			return MaskedShift(mName.Substring("avx512.mask.".Length, 4));
		return null;
	}

	// Conversions and moves

	/// Whether there is a rounding mode other than the current one.
	bool HasRounding(int argument)
	{
		if (mCall.mNumArgs != argument + 1)
			return false;
		let constant = Arg(argument) as ConstantInt;
		return (constant == null) || (constant.ZExtValue != 4);
	}

	const String cVectorConversions = "sse2.cvtdq2pd sse2.cvtdq2ps avx.cvtdq2.pd.256 avx.cvtdq2.ps.256 avx512.mask.cvtdq2pd.* avx512.mask.cvtudq2pd.* avx512.mask.cvtdq2ps.* avx512.mask.cvtudq2ps.* avx512.mask.cvtqq2pd.* avx512.mask.cvtuqq2pd.* avx512.mask.cvtqq2ps.256 avx512.mask.cvtqq2ps.512 avx512.mask.cvtuqq2ps.256 avx512.mask.cvtuqq2ps.512 sse2.cvtps2pd avx.cvt.ps2.pd.256 avx512.mask.cvtps2pd.128 avx512.mask.cvtps2pd.256";

	Value UpgradeConversion()
	{
		let type = mCall.mType;
		if (Is("avx512.broadcastm*"))
		{
			let element = Arg(0).mType.IsIntegerOf(8) ? mContext.Int64Type : mContext.Int32Type;
			return mBuilder.CreateVectorSplat(type.PrimitiveSizeInBits / element.PrimitiveSizeInBits, mBuilder.CreateZExt(Arg(0), element));
		}
		if (Is("avx512.mask.pbroadcast*"))
			return Masked(mBuilder.CreateVectorSplat(CountOf(Arg(1).mType), Arg(0)), 1);
		if (Is("sse.cvtsi2ss sse2.cvtsi2sd sse.cvtsi642ss sse2.cvtsi642sd"))
			return InsertFirst(mBuilder.CreateSIToFP(Arg(1), type.ScalarType), Arg(0));
		if (Is("avx512.cvtusi2sd"))
			return InsertFirst(mBuilder.CreateUIToFP(Arg(1), type.ScalarType), Arg(0));
		if (Is("sse2.cvtss2sd"))
			return InsertFirst(mBuilder.CreateFPExt(ExtractFirst(Arg(1)), type.ScalarType), Arg(0));
		if (Is(cVectorConversions))
		{
			var result = Arg(0);
			let sourceType = result.mType;
			if (type.NumElements < sourceType.NumElements)
				result = Shuffle(result, result, 2, scope (i) => i);
			let isUnsigned = mName.Contains("cvtu");
			if (sourceType.ScalarType == mContext.FloatType)
				result = mBuilder.CreateFPExt(result, type, "cvtps2pd");
			else if (HasRounding(3))
				result = CallX86(isUnsigned ? "avx512.uitofp.round" : "avx512.sitofp.round", scope IRType[](type, sourceType), result, Arg(3));
			else
				result = isUnsigned ? mBuilder.CreateUIToFP(result, type, "cvt") : mBuilder.CreateSIToFP(result, type, "cvt");
			return MaskedIf(mCall.mNumArgs >= 3, result, 1);
		}
		if (Is("avx512.mask.vcvtph2ps.* vcvtph2ps.*"))
		{
			var result = Arg(0);
			if (type.NumElements != result.mType.NumElements)
				result = Shuffle(result, result, 4, scope (i) => i);
			result = mBuilder.CreateBitCast(result, type.WithScalarType(mContext.GetSimple(.Half)));
			return MaskedIf(mCall.mNumArgs >= 3, mBuilder.CreateFPExt(result, type, "cvtph2ps"), 1);
		}
		if (Is("avx512.mask.pmov.qd.256 avx512.mask.pmov.qd.512 avx512.mask.pmov.wb.256 avx512.mask.pmov.wb.512"))
			return Masked(mBuilder.CreateTrunc(Arg(0), Arg(1).mType), 1);
		if (Is("avx512.mask.move.s*"))
		{
			let condition = mBuilder.CreateIsNotNull(mBuilder.CreateAnd(Arg(3), (uint64)1));
			let ifTrue = ExtractFirst(Arg(1));
			return InsertFirst(mBuilder.CreateSelect(condition, ifTrue, ExtractFirst(Arg(2))), Arg(0));
		}
		return null;
	}

	// Fused multiply-add and other operations with three operands

	Value ZeroOrFirst(bool isZeroMasked) => isZeroMasked ? mContext.GetNull(mCall.mType) : Arg(0);

	Value MultiplyAdd(Value a, Value b, Value c) => CallGeneric(.Fma, a.mType, a, b, c);

	Value UpgradeMaskedFMA(StringView operation, bool isMask3, bool isZeroMasked)
	{
		let isNegatedMul = operation[2] == 'n';
		let isNegatedAdd = operation[isNegatedMul ? 4 : 3] == 's';
		let isScalar = operation.Contains(".s");
		var a = Arg(0);
		var b = Arg(1);
		var c = Arg(2);
		if (isNegatedMul)
		{
			if (isMask3 || isZeroMasked)
				a = mBuilder.CreateFNeg(a);
			else
				b = mBuilder.CreateFNeg(b);
		}
		if (isNegatedAdd)
			c = mBuilder.CreateFNeg(c);
		if (!isScalar)
		{
			// The character before ".512" tells the type.
			let result = HasRounding(4) ? CallX86(scope $"avx512.vfmadd.{operation.Contains(".ps") ? "ps" : "pd"}.512", a, b, c, Arg(4)) : MultiplyAdd(a, b, c);
			return Select(Arg(3), result, isMask3 ? Arg(2) : ZeroOrFirst(isZeroMasked));
		}
		a = ExtractFirst(a);
		b = ExtractFirst(b);
		c = ExtractFirst(c);
		var result = HasRounding(4) ? CallX86(mName.EndsWith('d') ? "avx512.vfmadd.f64" : "avx512.vfmadd.f32", a, b, c, Arg(4)) : MultiplyAdd(a, b, c);
		// For mask3 with a negated addend, we need to create a new extractelement that avoids the negation above.
		let other = (isNegatedAdd && isMask3) ? ExtractFirst(Arg(2)) : isZeroMasked ? mContext.GetNull(result.mType) : isMask3 ? c : a;
		return InsertFirst(SelectScalar(Arg(3), result, other), Arg(isMask3 ? 2 : 0));
	}

	Value UpgradeMaskedFMAddSub(StringView operation, bool isMask3, bool isZeroMasked)
	{
		let isSubAdd = operation[3] == 's';
		let count = CountOf(mCall.mType);
		let a = Arg(0);
		let b = Arg(1);
		var c = Arg(2);
		Value result;
		if (mCall.mNumArgs == 5)
		{
			if (isSubAdd)
				c = mBuilder.CreateFNeg(c);
			result = CallX86(scope $"avx512.vfmaddsub.{operation.Contains(".ps") ? "ps" : "pd"}.512", a, b, c, Arg(4));
		}
		else
		{
			let added = MultiplyAdd(a, b, c);
			let subtracted = MultiplyAdd(a, b, mBuilder.CreateFNeg(c));
			result = Shuffle(isSubAdd ? added : subtracted, isSubAdd ? subtracted : added, count, scope (i) => i + (i % 2) * count);
		}
		return Select(Arg(3), result, isMask3 ? Arg(2) : ZeroOrFirst(isZeroMasked));
	}

	Value UpgradeFMA()
	{
		let type = mCall.mType;
		if (Is("fma.vfmadd.* fma.vfmsub.* fma.vfnmadd.* fma.vfnmsub.*"))
		{
			let isNegatedMul = NameAt(6) == 'n';
			let isNegatedAdd = NameAt(isNegatedMul ? 8 : 7) == 's';
			let isScalar = NameAt(isNegatedMul ? 12 : 11) == 's';
			var a = Arg(0);
			var b = Arg(1);
			var c = Arg(2);
			if (isScalar)
			{
				a = ExtractFirst(a);
				b = ExtractFirst(b);
				c = ExtractFirst(c);
			}
			if (isNegatedMul && !isScalar)
				a = mBuilder.CreateFNeg(a);
			if (isNegatedMul && isScalar)
				b = mBuilder.CreateFNeg(b);
			if (isNegatedAdd)
				c = mBuilder.CreateFNeg(c);
			let result = MultiplyAdd(a, b, c);
			return isScalar ? InsertFirst(result, Arg(0)) : result;
		}
		if (Is("fma4.vfmadd.s*"))
		{
			let a = ExtractFirst(Arg(0));
			let b = ExtractFirst(Arg(1));
			return InsertFirst(MultiplyAdd(a, b, ExtractFirst(Arg(2))), mContext.GetNull(type));
		}
		if (Is("fma.vfmsubadd.p*"))
			return CallX86(scope $"fma.vfmaddsub.{FloatSuffix(type)}{(type.PrimitiveSizeInBits == 256) ? ".256" : ""}", Arg(0), Arg(1), mBuilder.CreateFNeg(Arg(2)));
		let isMask3 = NameAt(11) == '3';
		let isZeroMasked = NameAt(11) == 'z';
		if (Is("avx512.mask.vfmadd.s* avx512.maskz.vfmadd.s* avx512.mask3.vfmadd.s* avx512.mask3.vfmsub.s* avx512.mask3.vfnmsub.s* avx512.mask.vfmadd.p* avx512.mask.vfnmadd.p* avx512.mask.vfnmsub.p* avx512.mask3.vfmadd.p* avx512.mask3.vfmsub.p* avx512.mask3.vfnmsub.p* avx512.maskz.vfmadd.p*"))
			return UpgradeMaskedFMA(mName.Substring((isMask3 || isZeroMasked) ? 13 : 12), isMask3, isZeroMasked);
		if (Is("avx512.mask.vfmaddsub.p* avx512.mask3.vfmaddsub.p* avx512.maskz.vfmaddsub.p* avx512.mask3.vfmsubadd.p*"))
			return UpgradeMaskedFMAddSub(mName.Substring((isMask3 || isZeroMasked) ? 13 : 12), isMask3, isZeroMasked);
		return null;
	}

	/// Selects elements of two vectors with indices that are the first argument or, for vpermt2var, the second one.
	Value PermuteTwo(bool isZeroMasked, bool isIndexForm)
	{
		let type = mCall.mType;
		StringView suffix;
		switch (type.ScalarSizeInBits)
		{
		case 64: suffix = type.IsFPOrFPVector ? "pd" : "q";
		case 32: suffix = type.IsFPOrFPVector ? "ps" : "d";
		case 16: suffix = "hi";
		case 8: suffix = "qi";
		default: suffix = "?";
		}
		// If this isn't index form we need to swap operand 0 and 1.
		let result = CallX86(scope $"avx512.vpermi2var.{suffix}.{type.PrimitiveSizeInBits}", Arg(isIndexForm ? 0 : 1), Arg(isIndexForm ? 1 : 0), Arg(2));
		let other = isZeroMasked ? mContext.GetNull(type) : mBuilder.CreateBitCast(Arg(1), type);
		return Select(Arg(3), result, other);
	}

	/// The products have the element type for the second and third argument, which old versions had as vectors of i32.
	Value DotProduct(StringView name, int elementWidth, bool isZeroMasked)
	{
		let width = mCall.mType.PrimitiveSizeInBits;
		var b = Arg(1);
		var c = Arg(2);
		if (b.mType.IsVector && b.mType.ElementType.IsIntegerOf(32) && c.mType.IsVector && c.mType.ElementType.IsIntegerOf(32))
		{
			let type = mContext.GetVector(mContext.GetInt(elementWidth), (.)(width / elementWidth));
			b = mBuilder.CreateBitCast(b, type);
			c = mBuilder.CreateBitCast(c, type);
		}
		return Select(Arg(3), CallX86(scope $"avx512.{name}.{width}", Arg(0), b, c), ZeroOrFirst(isZeroMasked));
	}

	Value UpgradeThreeOperands()
	{
		let type = mCall.mType;
		let width = type.PrimitiveSizeInBits;
		let isZeroMasked = NameAt(11) == 'z';
		if (Is("avx512.mask.pternlog.* avx512.maskz.pternlog.*"))
		{
			let result = CallX86(scope $"avx512.pternlog.{(type.ScalarSizeInBits == 32) ? "d" : "q"}.{width}", Arg(0), Arg(1), Arg(2), Arg(3));
			return Select(Arg(4), result, ZeroOrFirst(isZeroMasked));
		}
		if (Is("avx512.mask.vpmadd52* avx512.maskz.vpmadd52*"))
		{
			let isHigh = (NameAt(20) == 'h') || (NameAt(21) == 'h');
			return Select(Arg(3), CallX86(scope $"avx512.vpmadd52{isHigh ? "h" : "l"}.uq.{width}", Arg(0), Arg(1), Arg(2)), ZeroOrFirst(isZeroMasked));
		}
		if (Is("avx512.mask.vpermi2var.* avx512.mask.vpermt2var.* avx512.maskz.vpermt2var.*"))
			return PermuteTwo(isZeroMasked, NameAt(17) == 'i');
		if (Is("avx512.mask.vpdpbusd.* avx512.maskz.vpdpbusd.*"))
			return DotProduct("vpdpbusd", 8, isZeroMasked);
		if (Is("avx512.mask.vpdpbusds.* avx512.maskz.vpdpbusds.*"))
			return DotProduct("vpdpbusds", 8, isZeroMasked);
		if (Is("avx512.mask.vpdpwssd.* avx512.maskz.vpdpwssd.*"))
			return DotProduct("vpdpwssd", 16, isZeroMasked);
		if (Is("avx512.mask.vpdpwssds.* avx512.maskz.vpdpwssds.*"))
			return DotProduct("vpdpwssds", 16, isZeroMasked);
		if (Is("addcarryx.u32 addcarryx.u64 addcarry.u32 addcarry.u64 subborrow.u32 subborrow.u64"))
		{
			let result = CallX86(scope $"{mName.StartsWith('a') ? "addcarry" : "subborrow"}.{mName.EndsWith('2') ? "32" : "64"}", Arg(0), Arg(1), Arg(2));
			if (!mOwner.mError.IsEmpty)
				return result;
			// Extract the second result and store it.
			mBuilder.CreateAlignedStore(mBuilder.CreateExtractValue(result, (uint32)1), Arg(3), 1);
			return mBuilder.CreateExtractValue(result, (uint32)0);
		}
		return null;
	}

	/// The unmasked intrinsic that a masked one is made of now, or an empty text.
	void FindUnmasked(String result)
	{
		let name = mName.Substring("avx512.mask.".Length);
		let type = mCall.mType;
		let width = type.PrimitiveSizeInBits;
		let elementWidth = type.ScalarSizeInBits;
		let isFloat = type.IsFPOrFPVector;
		if (name.StartsWith("max.p") || name.StartsWith("min.p"))
		{
			let isDouble = elementWidth == 64;
			result.AppendF($"{(width == 256) ? "avx" : isDouble ? "sse2" : "sse"}.{name.Substring(0, 3)}.{FloatSuffix(type)}{(width == 256) ? ".256" : ""}");
		}
		else if (name.StartsWith("vpermilvar."))
			result.AppendF($"{(width == 512) ? "avx512" : "avx"}.vpermilvar.{FloatSuffix(type)}{(width == 512) ? ".512" : (width == 256) ? ".256" : ""}");
		else if (name.StartsWith("permvar."))
		{
			switch (elementWidth)
			{
			case 64: result.AppendF($"avx512.permvar.{isFloat ? "df" : "di"}.{width}");
			case 32:
				if (width == 256)
					result.Append(isFloat ? "avx2.permps" : "avx2.permd");
				else
					result.AppendF($"avx512.permvar.{isFloat ? "sf" : "si"}.{width}");
			case 16: result.AppendF($"avx512.permvar.hi.{width}");
			case 8: result.AppendF($"avx512.permvar.qi.{width}");
			}
		}
		else
		{
			switch (name)
			{
			case "cvtpd2dq.256": result.Append("avx.cvt.pd2dq.256");
			case "cvtpd2ps.256": result.Append("avx.cvt.pd2.ps.256");
			case "cvttpd2dq.256": result.Append("avx.cvtt.pd2dq.256");
			case "cvttps2dq.128": result.Append("sse2.cvttps2dq");
			case "cvttps2dq.256": result.Append("avx.cvtt.ps2dq.256");
			default:
				for (let (pattern, unmasked) in cMasked)
				{
					if (!AutoUpgrade.IsOneOf(name, pattern))
						continue;
					for (let candidate in unmasked.Split(' '))
					{
						if (width == (128 << @candidate.MatchIndex))
							result.Append(candidate);
					}
				}
			}
		}
	}

	Value UpgradeToUnmasked()
	{
		if (!mName.StartsWith("avx512.mask.") || (mCall.mNumArgs < 2))
			return null;
		let name = FindUnmasked(.. scope .());
		if (name.IsEmpty)
			return null;
		let args = scope List<Value>();
		for (int i < mCall.mNumArgs - 2)
			args.Add(Arg(i));
		return Masked(CallX86(name, params args), args.Count);
	}

	/// Creates what the call stands for. Null for calls without a result, and after an error.
	public Value Upgrade()
	{
		if (UpgradeStore())
			return null;
		let result = UpgradeCompare() ?? UpgradeMaskOperation() ?? UpgradeLoad() ?? UpgradeArithmetic() ?? UpgradeConversion() ?? UpgradeShuffle() ?? UpgradeFMA() ??
			UpgradeThreeOperands() ?? UpgradeToUnmasked();
		if (result == null)
			Unexpected();
		return result;
	}
}
