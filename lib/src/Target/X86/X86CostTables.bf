// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the cost tables in llvm/lib/Target/X86/X86TargetTransformInfo.cpp (arithmetic, shuffles, comparisons and selects)
using System;
using BeefLLVM.CodeGen;

namespace BeefLLVM.Target;

/// What a cost table lists: a kind of node of instruction selection or of shuffle.
enum X86CostOp : uint8
{
	SHL, SRL, SRA, SDIV, SREM, UDIV, UREM, MUL, ADD, SUB, AND, OR, XOR, PMULUDQ, FNEG, FADD, FSUB, FMUL, FDIV,
	Broadcast, Reverse, Splice, PermuteTwoSrc, PermuteSingleSrc, Select, SIGN_EXTEND, ZERO_EXTEND, TRUNCATE,
	SINT_TO_FP, UINT_TO_FP, FP_TO_SINT, FP_TO_UINT, FP_EXTEND, FP_ROUND, SETCC, SELECT, FSHL, ROTL, ROTR,
	VROTLI, CTPOP, CTLZ, CTTZ, ABS, BITREVERSE, BSWAP, SADDSAT, SMAX, SMIN, SMULO, UMULO, SSUBSAT, UADDSAT,
	UMAX, UMIN, USUBSAT, FMAXNUM, FSQRT, CTLZ_ZERO_UNDEF, CTTZ_ZERO_UNDEF, SADDO, UADDO
}

/// Costs of an operation on a legal type. A missing cost is not known.
struct X86CostEntry
{
	const uint8 cMissing = 255;

	public X86CostOp mOp;
	public MVT mType;
	/// For conversions, the type converted from.
	public MVT mFrom;
	uint8 mThroughput;
	uint8 mLatency;
	uint8 mCodeSize;
	uint8 mSizeAndLatency;

	public this(X86CostOp op, MVT type, uint8 throughput, uint8 latency = cMissing, uint8 codeSize = cMissing, uint8 sizeAndLatency = cMissing) :
		this(op, type, .Other, throughput, latency, codeSize, sizeAndLatency)
	{
	}

	public this(X86CostOp op, MVT type, MVT from, uint8 throughput, uint8 latency, uint8 codeSize, uint8 sizeAndLatency)
	{
		mOp = op;
		mType = type;
		mFrom = from;
		mThroughput = throughput;
		mLatency = latency;
		mCodeSize = codeSize;
		mSizeAndLatency = sizeAndLatency;
	}

	public int? GetCost(BeefLLVM.Analysis.TargetCostKind kind)
	{
		uint8 cost;
		switch (kind)
		{
		case .RecipThroughput: cost = mThroughput;
		case .Latency: cost = mLatency;
		case .CodeSize: cost = mCodeSize;
		case .SizeAndLatency: cost = mSizeAndLatency;
		}
		return (cost == cMissing) ? null : cost;
	}
}

static class X86CostTables
{
	public const X86CostEntry[9] cArithmeticGFNIUniformConst = .(
		.(.SHL, .v16i8, 1, 6, 1, 2), .(.SRL, .v16i8, 1, 6, 1, 2), .(.SRA, .v16i8, 1, 6, 1, 2), .(.SHL, .v32i8, 1, 6, 1, 2), .(.SRL, .v32i8, 1, 6, 1, 2),
		.(.SRA, .v32i8, 1, 6, 1, 2), .(.SHL, .v64i8, 1, 6, 1, 2), .(.SRL, .v64i8, 1, 6, 1, 2), .(.SRA, .v64i8, 1, 6, 1, 2));
	public const X86CostEntry[15] cArithmeticAVX512BWUniformConst = .(
		.(.SHL, .v16i8, 1, 7, 2, 3), .(.SRL, .v16i8, 1, 7, 2, 3), .(.SRA, .v16i8, 1, 8, 4, 5), .(.SHL, .v32i8, 1, 8, 2, 3), .(.SRL, .v32i8, 1, 8, 2, 3),
		.(.SRA, .v32i8, 1, 9, 4, 5), .(.SHL, .v64i8, 1, 8, 2, 3), .(.SRL, .v64i8, 1, 8, 2, 3), .(.SRA, .v64i8, 1, 9, 4, 6), .(.SHL, .v16i16, 1, 1, 1, 1),
		.(.SRL, .v16i16, 1, 1, 1, 1), .(.SRA, .v16i16, 1, 1, 1, 1), .(.SHL, .v32i16, 1, 1, 1, 1), .(.SRL, .v32i16, 1, 1, 1, 1), .(.SRA, .v32i16, 1, 1, 1, 1));
	public const X86CostEntry[23] cArithmeticAVX512UniformConst = .(
		.(.SHL, .v64i8, 2, 12, 5, 6), .(.SRL, .v64i8, 2, 12, 5, 6), .(.SRA, .v64i8, 3, 10, 12, 12), .(.SHL, .v16i16, 2, 7, 4, 4), .(.SRL, .v16i16, 2, 7, 4, 4),
		.(.SRA, .v16i16, 2, 7, 4, 4), .(.SHL, .v8i32, 1, 1, 1, 1), .(.SRL, .v8i32, 1, 1, 1, 1), .(.SRA, .v8i32, 1, 1, 1, 1), .(.SHL, .v16i32, 1, 1, 1, 1),
		.(.SRL, .v16i32, 1, 1, 1, 1), .(.SRA, .v16i32, 1, 1, 1, 1), .(.SRA, .v2i64, 1, 1, 1, 1), .(.SHL, .v4i64, 1, 1, 1, 1), .(.SRL, .v4i64, 1, 1, 1, 1),
		.(.SRA, .v4i64, 1, 1, 1, 1), .(.SHL, .v8i64, 1, 1, 1, 1), .(.SRL, .v8i64, 1, 1, 1, 1), .(.SRA, .v8i64, 1, 1, 1, 1), .(.SDIV, .v16i32, 6),
		.(.SREM, .v16i32, 8), .(.UDIV, .v16i32, 5), .(.UREM, .v16i32, 7));
	public const X86CostEntry[28] cArithmeticAVX2UniformConst = .(
		.(.SHL, .v16i8, 1, 8, 2, 3), .(.SRL, .v16i8, 1, 8, 2, 3), .(.SRA, .v16i8, 2, 10, 5, 6), .(.SHL, .v32i8, 2, 8, 2, 4), .(.SRL, .v32i8, 2, 8, 2, 4),
		.(.SRA, .v32i8, 3, 10, 5, 9), .(.SHL, .v8i16, 1, 1, 1, 1), .(.SRL, .v8i16, 1, 1, 1, 1), .(.SRA, .v8i16, 1, 1, 1, 1), .(.SHL, .v16i16, 2, 2, 1, 2),
		.(.SRL, .v16i16, 2, 2, 1, 2), .(.SRA, .v16i16, 2, 2, 1, 2), .(.SHL, .v4i32, 1, 1, 1, 1), .(.SRL, .v4i32, 1, 1, 1, 1), .(.SRA, .v4i32, 1, 1, 1, 1),
		.(.SHL, .v8i32, 2, 2, 1, 2), .(.SRL, .v8i32, 2, 2, 1, 2), .(.SRA, .v8i32, 2, 2, 1, 2), .(.SHL, .v2i64, 1, 1, 1, 1), .(.SRL, .v2i64, 1, 1, 1, 1),
		.(.SRA, .v2i64, 2, 3, 3, 3), .(.SHL, .v4i64, 2, 2, 1, 2), .(.SRL, .v4i64, 2, 2, 1, 2), .(.SRA, .v4i64, 4, 4, 3, 6), .(.SDIV, .v8i32, 6),
		.(.SREM, .v8i32, 8), .(.UDIV, .v8i32, 5), .(.UREM, .v8i32, 7));
	public const X86CostEntry[28] cArithmeticAVXUniformConst = .(
		.(.SHL, .v16i8, 2, 7, 2, 3), .(.SRL, .v16i8, 2, 7, 2, 3), .(.SRA, .v16i8, 3, 9, 5, 6), .(.SHL, .v32i8, 4, 7, 7, 8), .(.SRL, .v32i8, 4, 7, 7, 8),
		.(.SRA, .v32i8, 7, 7, 12, 13), .(.SHL, .v8i16, 1, 2, 1, 1), .(.SRL, .v8i16, 1, 2, 1, 1), .(.SRA, .v8i16, 1, 2, 1, 1), .(.SHL, .v16i16, 3, 6, 4, 5),
		.(.SRL, .v16i16, 3, 6, 4, 5), .(.SRA, .v16i16, 3, 6, 4, 5), .(.SHL, .v4i32, 1, 2, 1, 1), .(.SRL, .v4i32, 1, 2, 1, 1), .(.SRA, .v4i32, 1, 2, 1, 1),
		.(.SHL, .v8i32, 3, 6, 4, 5), .(.SRL, .v8i32, 3, 6, 4, 5), .(.SRA, .v8i32, 3, 6, 4, 5), .(.SHL, .v2i64, 1, 2, 1, 1), .(.SRL, .v2i64, 1, 2, 1, 1),
		.(.SRA, .v2i64, 2, 3, 3, 3), .(.SHL, .v4i64, 3, 6, 4, 5), .(.SRL, .v4i64, 3, 6, 4, 5), .(.SRA, .v4i64, 5, 7, 8, 9), .(.SDIV, .v8i32, 14),
		.(.SREM, .v8i32, 18), .(.UDIV, .v8i32, 12), .(.UREM, .v8i32, 16));
	public const X86CostEntry[16] cArithmeticSSE2UniformConst = .(
		.(.SHL, .v16i8, 1, 7, 2, 3), .(.SRL, .v16i8, 1, 7, 2, 3), .(.SRA, .v16i8, 3, 9, 5, 6), .(.SHL, .v8i16, 1, 1, 1, 1), .(.SRL, .v8i16, 1, 1, 1, 1),
		.(.SRA, .v8i16, 1, 1, 1, 1), .(.SHL, .v4i32, 1, 1, 1, 1), .(.SRL, .v4i32, 1, 1, 1, 1), .(.SRA, .v4i32, 1, 1, 1, 1), .(.SHL, .v2i64, 1, 1, 1, 1),
		.(.SRL, .v2i64, 1, 1, 1, 1), .(.SRA, .v2i64, 3, 5, 6, 6), .(.SDIV, .v4i32, 6), .(.SREM, .v4i32, 8), .(.UDIV, .v4i32, 5), .(.UREM, .v4i32, 7));
	public const X86CostEntry[8] cArithmeticAVX512BWConst = .(
		.(.SDIV, .v64i8, 14), .(.SREM, .v64i8, 16), .(.UDIV, .v64i8, 14), .(.UREM, .v64i8, 16), .(.SDIV, .v32i16, 6), .(.SREM, .v32i16, 8),
		.(.UDIV, .v32i16, 6), .(.UREM, .v32i16, 8));
	public const X86CostEntry[12] cArithmeticAVX512Const = .(
		.(.SDIV, .v64i8, 28), .(.SREM, .v64i8, 32), .(.UDIV, .v64i8, 28), .(.UREM, .v64i8, 32), .(.SDIV, .v32i16, 12), .(.SREM, .v32i16, 16),
		.(.UDIV, .v32i16, 12), .(.UREM, .v32i16, 16), .(.SDIV, .v16i32, 15), .(.SREM, .v16i32, 17), .(.UDIV, .v16i32, 15), .(.UREM, .v16i32, 17));
	public const X86CostEntry[12] cArithmeticAVX2Const = .(
		.(.SDIV, .v32i8, 14), .(.SREM, .v32i8, 16), .(.UDIV, .v32i8, 14), .(.UREM, .v32i8, 16), .(.SDIV, .v16i16, 6), .(.SREM, .v16i16, 8),
		.(.UDIV, .v16i16, 6), .(.UREM, .v16i16, 8), .(.SDIV, .v8i32, 15), .(.SREM, .v8i32, 19), .(.UDIV, .v8i32, 15), .(.UREM, .v8i32, 19));
	public const X86CostEntry[12] cArithmeticAVXConst = .(
		.(.SDIV, .v32i8, 30), .(.SREM, .v32i8, 34), .(.UDIV, .v32i8, 30), .(.UREM, .v32i8, 34), .(.SDIV, .v16i16, 14), .(.SREM, .v16i16, 18),
		.(.UDIV, .v16i16, 14), .(.UREM, .v16i16, 18), .(.SDIV, .v8i32, 32), .(.SREM, .v8i32, 38), .(.UDIV, .v8i32, 32), .(.UREM, .v8i32, 42));
	public const X86CostEntry[2] cArithmeticSSE41Const = .(
		.(.SDIV, .v4i32, 15), .(.SREM, .v4i32, 20));
	public const X86CostEntry[12] cArithmeticSSE2Const = .(
		.(.SDIV, .v16i8, 14), .(.SREM, .v16i8, 16), .(.UDIV, .v16i8, 14), .(.UREM, .v16i8, 16), .(.SDIV, .v8i16, 6), .(.SREM, .v8i16, 8), .(.UDIV, .v8i16, 6),
		.(.UREM, .v8i16, 8), .(.SDIV, .v4i32, 19), .(.SREM, .v4i32, 24), .(.UDIV, .v4i32, 15), .(.UREM, .v4i32, 20));
	public const X86CostEntry[12] cArithmeticAVX512BWUniform = .(
		.(.SHL, .v16i8, 3, 5, 5, 7), .(.SRL, .v16i8, 3, 10, 5, 8), .(.SRA, .v16i8, 4, 12, 8, 12), .(.SHL, .v32i8, 4, 7, 6, 8), .(.SRL, .v32i8, 4, 8, 7, 9),
		.(.SRA, .v32i8, 5, 10, 10, 13), .(.SHL, .v64i8, 4, 7, 6, 8), .(.SRL, .v64i8, 4, 8, 7, 10), .(.SRA, .v64i8, 5, 10, 10, 15),
		.(.SHL, .v32i16, 2, 4, 2, 3), .(.SRL, .v32i16, 2, 4, 2, 3), .(.SRA, .v32i16, 2, 4, 2, 3));
	public const X86CostEntry[13] cArithmeticAVX512Uniform = .(
		.(.SHL, .v32i16, 5, 10, 5, 7), .(.SRL, .v32i16, 5, 10, 5, 7), .(.SRA, .v32i16, 5, 10, 5, 7), .(.SHL, .v16i32, 2, 4, 2, 3),
		.(.SRL, .v16i32, 2, 4, 2, 3), .(.SRA, .v16i32, 2, 4, 2, 3), .(.SRA, .v2i64, 1, 2, 1, 2), .(.SHL, .v4i64, 1, 4, 1, 2), .(.SRL, .v4i64, 1, 4, 1, 2),
		.(.SRA, .v4i64, 1, 4, 1, 2), .(.SHL, .v8i64, 1, 4, 1, 2), .(.SRL, .v8i64, 1, 4, 1, 2), .(.SRA, .v8i64, 1, 4, 1, 2));
	public const X86CostEntry[24] cArithmeticAVX2Uniform = .(
		.(.SHL, .v16i8, 3, 5, 5, 7), .(.SRL, .v16i8, 3, 9, 5, 8), .(.SRA, .v16i8, 4, 5, 9, 13), .(.SHL, .v32i8, 4, 7, 6, 8), .(.SRL, .v32i8, 4, 8, 7, 9),
		.(.SRA, .v32i8, 6, 9, 11, 16), .(.SHL, .v8i16, 1, 2, 1, 2), .(.SRL, .v8i16, 1, 2, 1, 2), .(.SRA, .v8i16, 1, 2, 1, 2), .(.SHL, .v16i16, 2, 4, 2, 3),
		.(.SRL, .v16i16, 2, 4, 2, 3), .(.SRA, .v16i16, 2, 4, 2, 3), .(.SHL, .v4i32, 1, 2, 1, 2), .(.SRL, .v4i32, 1, 2, 1, 2), .(.SRA, .v4i32, 1, 2, 1, 2),
		.(.SHL, .v8i32, 2, 4, 2, 3), .(.SRL, .v8i32, 2, 4, 2, 3), .(.SRA, .v8i32, 2, 4, 2, 3), .(.SHL, .v2i64, 1, 2, 1, 2), .(.SRL, .v2i64, 1, 2, 1, 2),
		.(.SRA, .v2i64, 2, 4, 5, 7), .(.SHL, .v4i64, 2, 4, 1, 2), .(.SRL, .v4i64, 2, 4, 1, 2), .(.SRA, .v4i64, 4, 6, 5, 9));
	public const X86CostEntry[24] cArithmeticAVXUniform = .(
		.(.SHL, .v16i8, 4, 4, 6, 8), .(.SRL, .v16i8, 4, 8, 5, 8), .(.SRA, .v16i8, 6, 6, 9, 13), .(.SHL, .v32i8, 7, 8, 11, 14), .(.SRL, .v32i8, 7, 9, 10, 14),
		.(.SRA, .v32i8, 10, 11, 16, 21), .(.SHL, .v8i16, 1, 3, 1, 2), .(.SRL, .v8i16, 1, 3, 1, 2), .(.SRA, .v8i16, 1, 3, 1, 2), .(.SHL, .v16i16, 3, 7, 5, 7),
		.(.SRL, .v16i16, 3, 7, 5, 7), .(.SRA, .v16i16, 3, 7, 5, 7), .(.SHL, .v4i32, 1, 3, 1, 2), .(.SRL, .v4i32, 1, 3, 1, 2), .(.SRA, .v4i32, 1, 3, 1, 2),
		.(.SHL, .v8i32, 3, 7, 5, 7), .(.SRL, .v8i32, 3, 7, 5, 7), .(.SRA, .v8i32, 3, 7, 5, 7), .(.SHL, .v2i64, 1, 3, 1, 2), .(.SRL, .v2i64, 1, 3, 1, 2),
		.(.SRA, .v2i64, 3, 4, 5, 7), .(.SHL, .v4i64, 3, 7, 4, 6), .(.SRL, .v4i64, 3, 7, 4, 6), .(.SRA, .v4i64, 6, 7, 10, 13));
	public const X86CostEntry[12] cArithmeticSSE2Uniform = .(
		.(.SHL, .v16i8, 9, 10, 6, 9), .(.SRL, .v16i8, 9, 13, 5, 9), .(.SRA, .v16i8, 11, 15, 9, 13), .(.SHL, .v8i16, 2, 2, 1, 2), .(.SRL, .v8i16, 2, 2, 1, 2),
		.(.SRA, .v8i16, 2, 2, 1, 2), .(.SHL, .v4i32, 2, 2, 1, 2), .(.SRL, .v4i32, 2, 2, 1, 2), .(.SRA, .v4i32, 2, 2, 1, 2), .(.SHL, .v2i64, 2, 2, 1, 2),
		.(.SRL, .v2i64, 2, 2, 1, 2), .(.SRA, .v2i64, 5, 9, 5, 7));
	public const X86CostEntry[3] cArithmeticAVX512DQ = .(
		.(.MUL, .v2i64, 2, 15, 1, 3), .(.MUL, .v4i64, 2, 15, 1, 3), .(.MUL, .v8i64, 3, 15, 1, 3));
	public const X86CostEntry[34] cArithmeticAVX512BW = .(
		.(.SHL, .v16i8, 4, 8, 4, 5), .(.SRL, .v16i8, 4, 8, 4, 5), .(.SRA, .v16i8, 4, 8, 4, 5), .(.SHL, .v32i8, 4, 23, 11, 16), .(.SRL, .v32i8, 4, 30, 12, 18),
		.(.SRA, .v32i8, 6, 13, 24, 30), .(.SHL, .v64i8, 6, 19, 13, 15), .(.SRL, .v64i8, 7, 27, 15, 18), .(.SRA, .v64i8, 15, 15, 30, 30),
		.(.SHL, .v8i16, 1, 1, 1, 1), .(.SRL, .v8i16, 1, 1, 1, 1), .(.SRA, .v8i16, 1, 1, 1, 1), .(.SHL, .v16i16, 1, 1, 1, 1), .(.SRL, .v16i16, 1, 1, 1, 1),
		.(.SRA, .v16i16, 1, 1, 1, 1), .(.SHL, .v32i16, 1, 1, 1, 1), .(.SRL, .v32i16, 1, 1, 1, 1), .(.SRA, .v32i16, 1, 1, 1, 1), .(.ADD, .v64i8, 1, 1, 1, 1),
		.(.ADD, .v32i16, 1, 1, 1, 1), .(.ADD, .v32i8, 1, 1, 1, 1), .(.ADD, .v16i16, 1, 1, 1, 1), .(.ADD, .v8i32, 1, 1, 1, 1), .(.ADD, .v4i64, 1, 1, 1, 1),
		.(.SUB, .v64i8, 1, 1, 1, 1), .(.SUB, .v32i16, 1, 1, 1, 1), .(.MUL, .v16i8, 4, 12, 4, 5), .(.MUL, .v32i8, 3, 10, 7, 10), .(.MUL, .v64i8, 3, 11, 7, 10),
		.(.MUL, .v32i16, 1, 5, 1, 1), .(.SUB, .v32i8, 1, 1, 1, 1), .(.SUB, .v16i16, 1, 1, 1, 1), .(.SUB, .v8i32, 1, 1, 1, 1), .(.SUB, .v4i64, 1, 1, 1, 1));
	public const X86CostEntry[72] cArithmeticAVX512 = .(
		.(.SHL, .v64i8, 15, 19, 27, 33), .(.SRL, .v64i8, 15, 19, 30, 36), .(.SRA, .v64i8, 37, 37, 51, 63), .(.SHL, .v32i16, 11, 16, 11, 15),
		.(.SRL, .v32i16, 11, 16, 11, 15), .(.SRA, .v32i16, 11, 16, 11, 15), .(.SHL, .v4i32, 1, 1, 1, 1), .(.SRL, .v4i32, 1, 1, 1, 1),
		.(.SRA, .v4i32, 1, 1, 1, 1), .(.SHL, .v8i32, 1, 1, 1, 1), .(.SRL, .v8i32, 1, 1, 1, 1), .(.SRA, .v8i32, 1, 1, 1, 1), .(.SHL, .v16i32, 1, 1, 1, 1),
		.(.SRL, .v16i32, 1, 1, 1, 1), .(.SRA, .v16i32, 1, 1, 1, 1), .(.SHL, .v2i64, 1, 1, 1, 1), .(.SRL, .v2i64, 1, 1, 1, 1), .(.SRA, .v2i64, 1, 1, 1, 1),
		.(.SHL, .v4i64, 1, 1, 1, 1), .(.SRL, .v4i64, 1, 1, 1, 1), .(.SRA, .v4i64, 1, 1, 1, 1), .(.SHL, .v8i64, 1, 1, 1, 1), .(.SRL, .v8i64, 1, 1, 1, 1),
		.(.SRA, .v8i64, 1, 1, 1, 1), .(.ADD, .v64i8, 3, 7, 5, 5), .(.ADD, .v32i16, 3, 7, 5, 5), .(.SUB, .v64i8, 3, 7, 5, 5), .(.SUB, .v32i16, 3, 7, 5, 5),
		.(.AND, .v32i8, 1, 1, 1, 1), .(.AND, .v16i16, 1, 1, 1, 1), .(.AND, .v8i32, 1, 1, 1, 1), .(.AND, .v4i64, 1, 1, 1, 1), .(.OR, .v32i8, 1, 1, 1, 1),
		.(.OR, .v16i16, 1, 1, 1, 1), .(.OR, .v8i32, 1, 1, 1, 1), .(.OR, .v4i64, 1, 1, 1, 1), .(.XOR, .v32i8, 1, 1, 1, 1), .(.XOR, .v16i16, 1, 1, 1, 1),
		.(.XOR, .v8i32, 1, 1, 1, 1), .(.XOR, .v4i64, 1, 1, 1, 1), .(.MUL, .v16i32, 1, 10, 1, 2), .(.MUL, .v8i32, 1, 10, 1, 2), .(.MUL, .v4i32, 1, 10, 1, 2),
		.(.MUL, .v8i64, 6, 9, 8, 8), .(.MUL, .i64, 1), .(.PMULUDQ, .v8i64, 1, 5, 1, 1), .(.FNEG, .v8f64, 1, 1, 1, 2), .(.FADD, .v8f64, 1, 4, 1, 1),
		.(.FADD, .v4f64, 1, 4, 1, 1), .(.FSUB, .v8f64, 1, 4, 1, 1), .(.FSUB, .v4f64, 1, 4, 1, 1), .(.FMUL, .v8f64, 1, 4, 1, 1), .(.FMUL, .v4f64, 1, 4, 1, 1),
		.(.FMUL, .v2f64, 1, 4, 1, 1), .(.FMUL, .f64, 1, 4, 1, 1), .(.FDIV, .f64, 4, 14, 1, 1), .(.FDIV, .v2f64, 4, 14, 1, 1), .(.FDIV, .v4f64, 8, 14, 1, 1),
		.(.FDIV, .v8f64, 16, 23, 1, 3), .(.FNEG, .v16f32, 1, 1, 1, 2), .(.FADD, .v16f32, 1, 4, 1, 1), .(.FADD, .v8f32, 1, 4, 1, 1),
		.(.FSUB, .v16f32, 1, 4, 1, 1), .(.FSUB, .v8f32, 1, 4, 1, 1), .(.FMUL, .v16f32, 1, 4, 1, 1), .(.FMUL, .v8f32, 1, 4, 1, 1), .(.FMUL, .v4f32, 1, 4, 1, 1),
		.(.FMUL, .f32, 1, 4, 1, 1), .(.FDIV, .f32, 3, 11, 1, 1), .(.FDIV, .v4f32, 3, 11, 1, 1), .(.FDIV, .v8f32, 5, 11, 1, 1), .(.FDIV, .v16f32, 10, 18, 1, 3));
	public const X86CostEntry[10] cArithmeticAVX2Shift = .(
		.(.SHL, .v4i32, 2, 3, 1, 3), .(.SRL, .v4i32, 2, 3, 1, 3), .(.SRA, .v4i32, 2, 3, 1, 3), .(.SHL, .v8i32, 4, 4, 1, 3), .(.SRL, .v8i32, 4, 4, 1, 3),
		.(.SRA, .v8i32, 4, 4, 1, 3), .(.SHL, .v2i64, 2, 3, 1, 1), .(.SRL, .v2i64, 2, 3, 1, 1), .(.SHL, .v4i64, 4, 4, 1, 2), .(.SRL, .v4i64, 4, 4, 1, 2));
	public const X86CostEntry[24] cArithmeticXOPShift = .(
		.(.SHL, .v16i8, 1, 3, 1, 1), .(.SRL, .v16i8, 2, 3, 1, 1), .(.SRA, .v16i8, 2, 3, 1, 1), .(.SHL, .v8i16, 1, 3, 1, 1), .(.SRL, .v8i16, 2, 3, 1, 1),
		.(.SRA, .v8i16, 2, 3, 1, 1), .(.SHL, .v4i32, 1, 3, 1, 1), .(.SRL, .v4i32, 2, 3, 1, 1), .(.SRA, .v4i32, 2, 3, 1, 1), .(.SHL, .v2i64, 1, 3, 1, 1),
		.(.SRL, .v2i64, 2, 3, 1, 1), .(.SRA, .v2i64, 2, 3, 1, 1), .(.SHL, .v32i8, 4, 7, 5, 6), .(.SRL, .v32i8, 6, 7, 5, 6), .(.SRA, .v32i8, 6, 7, 5, 6),
		.(.SHL, .v16i16, 4, 7, 5, 6), .(.SRL, .v16i16, 6, 7, 5, 6), .(.SRA, .v16i16, 6, 7, 5, 6), .(.SHL, .v8i32, 4, 7, 5, 6), .(.SRL, .v8i32, 6, 7, 5, 6),
		.(.SRA, .v8i32, 6, 7, 5, 6), .(.SHL, .v4i64, 4, 7, 5, 6), .(.SRL, .v4i64, 6, 7, 5, 6), .(.SRA, .v4i64, 6, 7, 5, 6));
	public const X86CostEntry[4] cArithmeticGLM = .(
		.(.FDIV, .f32, 18, 19, 1, 1), .(.FDIV, .v4f32, 35, 36, 1, 1), .(.FDIV, .f64, 33, 34, 1, 1), .(.FDIV, .v2f64, 65, 66, 1, 1));
	public const X86CostEntry[15] cArithmeticSLM = .(
		.(.MUL, .v4i32, 11, 11, 1, 7), .(.MUL, .v8i16, 2, 5, 1, 1), .(.FMUL, .f64, 2, 5, 1, 1), .(.FMUL, .f32, 1, 4, 1, 1), .(.FMUL, .v2f64, 4, 7, 1, 1),
		.(.FMUL, .v4f32, 2, 5, 1, 1), .(.FDIV, .f32, 17, 19, 1, 1), .(.FDIV, .v4f32, 39, 39, 1, 6), .(.FDIV, .f64, 32, 34, 1, 1),
		.(.FDIV, .v2f64, 69, 69, 1, 6), .(.FADD, .v2f64, 2, 4, 1, 1), .(.FSUB, .v2f64, 2, 4, 1, 1), .(.MUL, .v2i64, 17, 22, 9, 9), .(.ADD, .v2i64, 4, 2, 1, 2),
		.(.SUB, .v2i64, 4, 2, 1, 2));
	public const X86CostEntry[56] cArithmeticAVX2 = .(
		.(.SHL, .v16i8, 6, 21, 11, 16), .(.SHL, .v32i8, 6, 23, 11, 22), .(.SHL, .v8i16, 5, 18, 5, 10), .(.SHL, .v16i16, 8, 10, 10, 14),
		.(.SRL, .v16i8, 6, 27, 12, 18), .(.SRL, .v32i8, 8, 30, 12, 24), .(.SRL, .v8i16, 5, 11, 5, 10), .(.SRL, .v16i16, 8, 10, 10, 14),
		.(.SRA, .v16i8, 17, 17, 24, 30), .(.SRA, .v32i8, 18, 20, 24, 43), .(.SRA, .v8i16, 5, 11, 5, 10), .(.SRA, .v16i16, 8, 10, 10, 14),
		.(.SRA, .v2i64, 4, 5, 5, 5), .(.SRA, .v4i64, 8, 8, 5, 9), .(.SUB, .v32i8, 1, 1, 1, 2), .(.ADD, .v32i8, 1, 1, 1, 2), .(.SUB, .v16i16, 1, 1, 1, 2),
		.(.ADD, .v16i16, 1, 1, 1, 2), .(.SUB, .v8i32, 1, 1, 1, 2), .(.ADD, .v8i32, 1, 1, 1, 2), .(.SUB, .v4i64, 1, 1, 1, 2), .(.ADD, .v4i64, 1, 1, 1, 2),
		.(.MUL, .v16i8, 5, 18, 6, 12), .(.MUL, .v32i8, 4, 8, 8, 16), .(.MUL, .v16i16, 2, 5, 1, 2), .(.MUL, .v8i32, 4, 10, 1, 2), .(.MUL, .v4i32, 2, 10, 1, 2),
		.(.MUL, .v4i64, 6, 10, 8, 13), .(.MUL, .v2i64, 6, 10, 8, 8), .(.PMULUDQ, .v4i64, 1, 5, 1, 1), .(.FNEG, .v4f64, 1, 1, 1, 2),
		.(.FNEG, .v8f32, 1, 1, 1, 2), .(.FADD, .f64, 1, 4, 1, 1), .(.FADD, .f32, 1, 4, 1, 1), .(.FADD, .v2f64, 1, 4, 1, 1), .(.FADD, .v4f32, 1, 4, 1, 1),
		.(.FADD, .v4f64, 1, 4, 1, 2), .(.FADD, .v8f32, 1, 4, 1, 2), .(.FSUB, .f64, 1, 4, 1, 1), .(.FSUB, .f32, 1, 4, 1, 1), .(.FSUB, .v2f64, 1, 4, 1, 1),
		.(.FSUB, .v4f32, 1, 4, 1, 1), .(.FSUB, .v4f64, 1, 4, 1, 2), .(.FSUB, .v8f32, 1, 4, 1, 2), .(.FMUL, .f64, 1, 5, 1, 1), .(.FMUL, .f32, 1, 5, 1, 1),
		.(.FMUL, .v2f64, 1, 5, 1, 1), .(.FMUL, .v4f32, 1, 5, 1, 1), .(.FMUL, .v4f64, 1, 5, 1, 2), .(.FMUL, .v8f32, 1, 5, 1, 2), .(.FDIV, .f32, 7, 13, 1, 1),
		.(.FDIV, .v4f32, 7, 13, 1, 1), .(.FDIV, .v8f32, 14, 21, 1, 3), .(.FDIV, .f64, 14, 20, 1, 1), .(.FDIV, .v2f64, 14, 20, 1, 1),
		.(.FDIV, .v4f64, 28, 35, 1, 3));
	public const X86CostEntry[79] cArithmeticAVX1 = .(
		.(.MUL, .v32i8, 10, 11, 18, 19), .(.MUL, .v16i8, 5, 6, 8, 12), .(.MUL, .v16i16, 4, 8, 5, 6), .(.MUL, .v8i32, 5, 8, 5, 10), .(.MUL, .v4i32, 2, 5, 1, 3),
		.(.MUL, .v4i64, 12, 15, 19, 20), .(.PMULUDQ, .v4i64, 3, 5, 5, 6), .(.AND, .v32i8, 1, 1, 1, 2), .(.AND, .v16i16, 1, 1, 1, 2),
		.(.AND, .v8i32, 1, 1, 1, 2), .(.AND, .v4i64, 1, 1, 1, 2), .(.OR, .v32i8, 1, 1, 1, 2), .(.OR, .v16i16, 1, 1, 1, 2), .(.OR, .v8i32, 1, 1, 1, 2),
		.(.OR, .v4i64, 1, 1, 1, 2), .(.XOR, .v32i8, 1, 1, 1, 2), .(.XOR, .v16i16, 1, 1, 1, 2), .(.XOR, .v8i32, 1, 1, 1, 2), .(.XOR, .v4i64, 1, 1, 1, 2),
		.(.SUB, .v32i8, 4, 2, 5, 6), .(.ADD, .v32i8, 4, 2, 5, 6), .(.SUB, .v16i16, 4, 2, 5, 6), .(.ADD, .v16i16, 4, 2, 5, 6), .(.SUB, .v8i32, 4, 2, 5, 6),
		.(.ADD, .v8i32, 4, 2, 5, 6), .(.SUB, .v4i64, 4, 2, 5, 6), .(.ADD, .v4i64, 4, 2, 5, 6), .(.SUB, .v2i64, 1, 1, 1, 1), .(.ADD, .v2i64, 1, 1, 1, 1),
		.(.SHL, .v16i8, 10, 21, 11, 17), .(.SHL, .v32i8, 22, 22, 27, 40), .(.SHL, .v8i16, 6, 9, 11, 11), .(.SHL, .v16i16, 13, 16, 24, 25),
		.(.SHL, .v4i32, 3, 11, 4, 6), .(.SHL, .v8i32, 9, 11, 12, 17), .(.SHL, .v2i64, 2, 4, 4, 6), .(.SHL, .v4i64, 6, 7, 11, 15),
		.(.SRL, .v16i8, 11, 27, 12, 18), .(.SRL, .v32i8, 23, 23, 30, 43), .(.SRL, .v8i16, 13, 16, 14, 22), .(.SRL, .v16i16, 28, 30, 31, 48),
		.(.SRL, .v4i32, 6, 7, 12, 16), .(.SRL, .v8i32, 14, 14, 26, 34), .(.SRL, .v2i64, 2, 4, 4, 6), .(.SRL, .v4i64, 6, 7, 11, 15),
		.(.SRA, .v16i8, 21, 22, 24, 36), .(.SRA, .v32i8, 44, 45, 51, 76), .(.SRA, .v8i16, 13, 16, 14, 22), .(.SRA, .v16i16, 28, 30, 31, 48),
		.(.SRA, .v4i32, 6, 7, 12, 16), .(.SRA, .v8i32, 14, 14, 26, 34), .(.SRA, .v2i64, 5, 6, 10, 14), .(.SRA, .v4i64, 12, 12, 22, 30),
		.(.FNEG, .v4f64, 2, 2, 1, 2), .(.FNEG, .v8f32, 2, 2, 1, 2), .(.FADD, .f64, 1, 5, 1, 1), .(.FADD, .f32, 1, 5, 1, 1), .(.FADD, .v2f64, 1, 5, 1, 1),
		.(.FADD, .v4f32, 1, 5, 1, 1), .(.FADD, .v4f64, 2, 5, 1, 2), .(.FADD, .v8f32, 2, 5, 1, 2), .(.FSUB, .f64, 1, 5, 1, 1), .(.FSUB, .f32, 1, 5, 1, 1),
		.(.FSUB, .v2f64, 1, 5, 1, 1), .(.FSUB, .v4f32, 1, 5, 1, 1), .(.FSUB, .v4f64, 2, 5, 1, 2), .(.FSUB, .v8f32, 2, 5, 1, 2), .(.FMUL, .f64, 2, 5, 1, 1),
		.(.FMUL, .f32, 1, 5, 1, 1), .(.FMUL, .v2f64, 2, 5, 1, 1), .(.FMUL, .v4f32, 1, 5, 1, 1), .(.FMUL, .v4f64, 4, 5, 1, 2), .(.FMUL, .v8f32, 2, 5, 1, 2),
		.(.FDIV, .f32, 14, 14, 1, 1), .(.FDIV, .v4f32, 14, 14, 1, 1), .(.FDIV, .v8f32, 28, 29, 1, 3), .(.FDIV, .f64, 22, 22, 1, 1),
		.(.FDIV, .v2f64, 22, 22, 1, 1), .(.FDIV, .v4f64, 44, 45, 1, 3));
	public const X86CostEntry[17] cArithmeticSSE42 = .(
		.(.FADD, .f64, 1, 3, 1, 1), .(.FADD, .f32, 1, 3, 1, 1), .(.FADD, .v2f64, 1, 3, 1, 1), .(.FADD, .v4f32, 1, 3, 1, 1), .(.FSUB, .f64, 1, 3, 1, 1),
		.(.FSUB, .f32, 1, 3, 1, 1), .(.FSUB, .v2f64, 1, 3, 1, 1), .(.FSUB, .v4f32, 1, 3, 1, 1), .(.FMUL, .f64, 1, 5, 1, 1), .(.FMUL, .f32, 1, 5, 1, 1),
		.(.FMUL, .v2f64, 1, 5, 1, 1), .(.FMUL, .v4f32, 1, 5, 1, 1), .(.FDIV, .f32, 14, 14, 1, 1), .(.FDIV, .v4f32, 14, 14, 1, 1), .(.FDIV, .f64, 22, 22, 1, 1),
		.(.FDIV, .v2f64, 22, 22, 1, 1), .(.MUL, .v2i64, 6, 10, 10, 10));
	public const X86CostEntry[12] cArithmeticSSE41 = .(
		.(.SHL, .v16i8, 15, 24, 17, 22), .(.SHL, .v8i16, 11, 14, 11, 11), .(.SHL, .v4i32, 14, 20, 4, 10), .(.SRL, .v16i8, 16, 27, 18, 24),
		.(.SRL, .v8i16, 22, 26, 23, 27), .(.SRL, .v4i32, 16, 17, 15, 19), .(.SRL, .v2i64, 4, 6, 5, 7), .(.SRA, .v16i8, 38, 41, 30, 36),
		.(.SRA, .v8i16, 22, 26, 23, 27), .(.SRA, .v4i32, 16, 17, 15, 19), .(.SRA, .v2i64, 8, 17, 5, 7), .(.MUL, .v4i32, 2, 11, 1, 1));
	public const X86CostEntry[1] cArithmeticSSSE3 = .(
		.(.MUL, .v16i8, 5, 18, 10, 12));
	public const X86CostEntry[47] cArithmeticSSE2 = .(
		.(.SHL, .v16i8, 13, 21, 26, 28), .(.SHL, .v8i16, 24, 27, 16, 20), .(.SHL, .v4i32, 17, 19, 10, 12), .(.SHL, .v2i64, 4, 6, 5, 7),
		.(.SRL, .v16i8, 14, 28, 27, 30), .(.SRL, .v8i16, 16, 19, 31, 31), .(.SRL, .v4i32, 12, 12, 15, 19), .(.SRL, .v2i64, 4, 6, 5, 7),
		.(.SRA, .v16i8, 27, 30, 54, 54), .(.SRA, .v8i16, 16, 19, 31, 31), .(.SRA, .v4i32, 12, 12, 15, 19), .(.SRA, .v2i64, 8, 11, 12, 16),
		.(.AND, .v16i8, 1, 1, 1, 1), .(.AND, .v8i16, 1, 1, 1, 1), .(.AND, .v4i32, 1, 1, 1, 1), .(.AND, .v2i64, 1, 1, 1, 1), .(.OR, .v16i8, 1, 1, 1, 1),
		.(.OR, .v8i16, 1, 1, 1, 1), .(.OR, .v4i32, 1, 1, 1, 1), .(.OR, .v2i64, 1, 1, 1, 1), .(.XOR, .v16i8, 1, 1, 1, 1), .(.XOR, .v8i16, 1, 1, 1, 1),
		.(.XOR, .v4i32, 1, 1, 1, 1), .(.XOR, .v2i64, 1, 1, 1, 1), .(.ADD, .v2i64, 1, 2, 1, 2), .(.SUB, .v2i64, 1, 2, 1, 2), .(.MUL, .v16i8, 6, 18, 12, 12),
		.(.MUL, .v8i16, 1, 5, 1, 1), .(.MUL, .v4i32, 6, 8, 7, 7), .(.MUL, .v2i64, 7, 10, 10, 10), .(.PMULUDQ, .v2i64, 1, 5, 1, 1),
		.(.FDIV, .f32, 23, 23, 1, 1), .(.FDIV, .v4f32, 39, 39, 1, 1), .(.FDIV, .f64, 38, 38, 1, 1), .(.FDIV, .v2f64, 69, 69, 1, 1), .(.FNEG, .f32, 1, 1, 1, 1),
		.(.FNEG, .f64, 1, 1, 1, 1), .(.FNEG, .v4f32, 1, 1, 1, 1), .(.FNEG, .v2f64, 1, 1, 1, 1), .(.FADD, .f32, 2, 3, 1, 1), .(.FADD, .f64, 2, 3, 1, 1),
		.(.FADD, .v2f64, 2, 3, 1, 1), .(.FSUB, .f32, 2, 3, 1, 1), .(.FSUB, .f64, 2, 3, 1, 1), .(.FSUB, .v2f64, 2, 3, 1, 1), .(.FMUL, .f64, 2, 5, 1, 1),
		.(.FMUL, .v2f64, 2, 5, 1, 1));
	public const X86CostEntry[10] cArithmeticSSE1 = .(
		.(.FDIV, .f32, 17, 18, 1, 1), .(.FDIV, .v4f32, 34, 48, 1, 1), .(.FNEG, .f32, 2, 2, 1, 2), .(.FNEG, .v4f32, 2, 2, 1, 2), .(.FADD, .f32, 1, 3, 1, 1),
		.(.FADD, .v4f32, 2, 3, 1, 1), .(.FSUB, .f32, 1, 3, 1, 1), .(.FSUB, .v4f32, 2, 3, 1, 1), .(.FMUL, .f32, 2, 5, 1, 1), .(.FMUL, .v4f32, 2, 5, 1, 1));
	public const X86CostEntry[3] cArithmeticX64 = .(
		.(.ADD, .i64, 1), .(.SUB, .i64, 1), .(.MUL, .i64, 2, 6, 1, 2));
	public const X86CostEntry[14] cArithmeticX86 = .(
		.(.ADD, .i8, 1), .(.ADD, .i16, 1), .(.ADD, .i32, 1), .(.SUB, .i8, 1), .(.SUB, .i16, 1), .(.SUB, .i32, 1), .(.MUL, .i8, 3, 4, 1, 1),
		.(.MUL, .i16, 2, 4, 1, 1), .(.MUL, .i32, 1, 4, 1, 1), .(.FNEG, .f64, 2, 2, 1, 3), .(.FADD, .f64, 2, 3, 1, 1), .(.FSUB, .f64, 2, 3, 1, 1),
		.(.FMUL, .f64, 2, 5, 1, 1), .(.FDIV, .f64, 38, 38, 1, 1));

	public const X86CostEntry[23] cShuffleSSE2SubVector = .(
		.(.Broadcast, .v4i16, 1, 1, 1, 1), .(.Broadcast, .v2i16, 1, 1, 1, 1), .(.Broadcast, .v8i8, 2, 2, 2, 2), .(.Broadcast, .v4i8, 2, 2, 2, 2),
		.(.Broadcast, .v2i8, 1, 1, 1, 1), .(.Reverse, .v4i16, 1, 1, 1, 1), .(.Reverse, .v2i16, 1, 1, 1, 1), .(.Reverse, .v4i8, 3, 3, 3, 3),
		.(.Reverse, .v2i8, 1, 1, 1, 1), .(.Splice, .v4i16, 2, 2, 2, 2), .(.Splice, .v2i16, 2, 2, 2, 2), .(.Splice, .v4i8, 2, 2, 2, 2),
		.(.Splice, .v2i8, 2, 2, 2, 2), .(.PermuteTwoSrc, .v4i16, 2, 2, 2, 2), .(.PermuteTwoSrc, .v2i16, 2, 2, 2, 2), .(.PermuteTwoSrc, .v8i8, 7, 7, 7, 7),
		.(.PermuteTwoSrc, .v4i8, 4, 4, 4, 4), .(.PermuteTwoSrc, .v2i8, 2, 2, 2, 2), .(.PermuteSingleSrc, .v4i16, 1, 1, 1, 1),
		.(.PermuteSingleSrc, .v2i16, 1, 1, 1, 1), .(.PermuteSingleSrc, .v8i8, 5, 5, 5, 5), .(.PermuteSingleSrc, .v4i8, 3, 3, 3, 3),
		.(.PermuteSingleSrc, .v2i8, 1, 1, 1, 1));
	public const X86CostEntry[7] cShuffleAVX512VBMI = .(
		.(.Reverse, .v64i8, 1, 1, 1, 1), .(.Reverse, .v32i8, 1, 1, 1, 1), .(.PermuteSingleSrc, .v64i8, 1, 1, 1, 1), .(.PermuteSingleSrc, .v32i8, 1, 1, 1, 1),
		.(.PermuteTwoSrc, .v64i8, 2, 2, 2, 2), .(.PermuteTwoSrc, .v32i8, 2, 2, 2, 2), .(.PermuteTwoSrc, .v16i8, 2, 2, 2, 2));
	public const X86CostEntry[23] cShuffleAVX512BW = .(
		.(.Broadcast, .v32i16, 1, 3, 1, 1), .(.Broadcast, .v32f16, 1, 3, 1, 1), .(.Broadcast, .v64i8, 1, 3, 1, 1), .(.Reverse, .v32i16, 2, 6, 2, 4),
		.(.Reverse, .v32f16, 2, 6, 2, 4), .(.Reverse, .v16i16, 2, 2, 2, 2), .(.Reverse, .v16f16, 2, 2, 2, 2), .(.Reverse, .v64i8, 2, 9, 2, 3),
		.(.PermuteSingleSrc, .v32i16, 2, 2, 2, 2), .(.PermuteSingleSrc, .v32f16, 2, 2, 2, 2), .(.PermuteSingleSrc, .v16i16, 2, 2, 2, 2),
		.(.PermuteSingleSrc, .v16f16, 2, 2, 2, 2), .(.PermuteSingleSrc, .v64i8, 8, 8, 8, 8), .(.PermuteTwoSrc, .v32i16, 2, 2, 2, 2),
		.(.PermuteTwoSrc, .v32f16, 2, 2, 2, 2), .(.PermuteTwoSrc, .v16i16, 2, 2, 2, 2), .(.PermuteTwoSrc, .v8i16, 2, 2, 2, 2),
		.(.PermuteTwoSrc, .v64i8, 19, 19, 19, 19), .(.Select, .v32i16, 1, 1, 1, 1), .(.Select, .v64i8, 1, 1, 1, 1), .(.Splice, .v32i16, 2, 2, 2, 2),
		.(.Splice, .v32f16, 2, 2, 2, 2), .(.Splice, .v64i8, 2, 2, 2, 2));
	public const X86CostEntry[70] cShuffleAVX512 = .(
		.(.Broadcast, .v8f64, 1, 3, 1, 1), .(.Broadcast, .v4f64, 1, 3, 1, 1), .(.Broadcast, .v16f32, 1, 3, 1, 1), .(.Broadcast, .v8f32, 1, 3, 1, 1),
		.(.Broadcast, .v8i64, 1, 3, 1, 1), .(.Broadcast, .v4i64, 1, 3, 1, 1), .(.Broadcast, .v16i32, 1, 3, 1, 1), .(.Broadcast, .v8i32, 1, 3, 1, 1),
		.(.Broadcast, .v32i16, 1, 3, 1, 1), .(.Broadcast, .v16i16, 1, 3, 1, 1), .(.Broadcast, .v32f16, 1, 3, 1, 1), .(.Broadcast, .v16f16, 1, 3, 1, 1),
		.(.Broadcast, .v64i8, 1, 3, 1, 1), .(.Broadcast, .v32i8, 1, 3, 1, 1), .(.Reverse, .v8f64, 1, 5, 2, 3), .(.Reverse, .v16f32, 1, 3, 2, 3),
		.(.Reverse, .v8i64, 1, 5, 2, 3), .(.Reverse, .v16i32, 1, 3, 2, 3), .(.Reverse, .v32i16, 7, 7, 7, 7), .(.Reverse, .v32f16, 7, 7, 7, 7),
		.(.Reverse, .v64i8, 7, 7, 7, 7), .(.Splice, .v8f64, 1, 1, 1, 1), .(.Splice, .v4f64, 1, 1, 1, 1), .(.Splice, .v16f32, 1, 1, 1, 1),
		.(.Splice, .v8f32, 1, 1, 1, 1), .(.Splice, .v8i64, 1, 1, 1, 1), .(.Splice, .v4i64, 1, 1, 1, 1), .(.Splice, .v16i32, 1, 1, 1, 1),
		.(.Splice, .v8i32, 1, 1, 1, 1), .(.Splice, .v32i16, 4, 4, 4, 4), .(.Splice, .v32f16, 4, 4, 4, 4), .(.Splice, .v64i8, 4, 4, 4, 4),
		.(.PermuteSingleSrc, .v8f64, 1, 3, 1, 1), .(.PermuteSingleSrc, .v4f64, 1, 3, 1, 1), .(.PermuteSingleSrc, .v2f64, 1, 3, 1, 1),
		.(.PermuteSingleSrc, .v16f32, 1, 3, 1, 1), .(.PermuteSingleSrc, .v8f32, 1, 3, 1, 1), .(.PermuteSingleSrc, .v4f32, 1, 3, 1, 1),
		.(.PermuteSingleSrc, .v8i64, 1, 3, 1, 1), .(.PermuteSingleSrc, .v4i64, 1, 3, 1, 1), .(.PermuteSingleSrc, .v2i64, 1, 3, 1, 1),
		.(.PermuteSingleSrc, .v16i32, 1, 3, 1, 1), .(.PermuteSingleSrc, .v8i32, 1, 3, 1, 1), .(.PermuteSingleSrc, .v4i32, 1, 3, 1, 1),
		.(.PermuteSingleSrc, .v16i8, 1, 3, 1, 1), .(.PermuteTwoSrc, .v8f64, 1, 3, 1, 1), .(.PermuteTwoSrc, .v16f32, 1, 3, 1, 1),
		.(.PermuteTwoSrc, .v8i64, 1, 3, 1, 1), .(.PermuteTwoSrc, .v16i32, 1, 3, 1, 1), .(.PermuteTwoSrc, .v4f64, 1, 3, 1, 1),
		.(.PermuteTwoSrc, .v8f32, 1, 3, 1, 1), .(.PermuteTwoSrc, .v4i64, 1, 3, 1, 1), .(.PermuteTwoSrc, .v8i32, 1, 3, 1, 1),
		.(.PermuteTwoSrc, .v2f64, 1, 3, 1, 1), .(.PermuteTwoSrc, .v4f32, 1, 3, 1, 1), .(.PermuteTwoSrc, .v2i64, 1, 3, 1, 1),
		.(.PermuteTwoSrc, .v4i32, 1, 3, 1, 1), .(.PermuteSingleSrc, .v32i16, 14, 14, 14, 14), .(.PermuteSingleSrc, .v32f16, 14, 14, 14, 14),
		.(.PermuteSingleSrc, .v64i8, 14, 14, 14, 14), .(.PermuteTwoSrc, .v32i16, 42, 42, 42, 42), .(.PermuteTwoSrc, .v32f16, 42, 42, 42, 42),
		.(.PermuteTwoSrc, .v64i8, 42, 42, 42, 42), .(.Select, .v32i16, 1, 1, 1, 1), .(.Select, .v32f16, 1, 1, 1, 1), .(.Select, .v64i8, 1, 1, 1, 1),
		.(.Select, .v8f64, 1, 1, 1, 1), .(.Select, .v16f32, 1, 1, 1, 1), .(.Select, .v8i64, 1, 1, 1, 1), .(.Select, .v16i32, 1, 1, 1, 1));
	public const X86CostEntry[10] cShuffleAVX2InLane = .(
		.(.PermuteSingleSrc, .v16i16, 1, 1, 1, 1), .(.PermuteSingleSrc, .v16f16, 1, 1, 1, 1), .(.PermuteSingleSrc, .v32i8, 1, 1, 1, 1),
		.(.PermuteTwoSrc, .v4f64, 2, 2, 2, 2), .(.PermuteTwoSrc, .v8f32, 2, 2, 2, 2), .(.PermuteTwoSrc, .v4i64, 2, 2, 2, 2),
		.(.PermuteTwoSrc, .v8i32, 2, 2, 2, 2), .(.PermuteTwoSrc, .v16i16, 2, 2, 2, 2), .(.PermuteTwoSrc, .v16f16, 2, 2, 2, 2),
		.(.PermuteTwoSrc, .v32i8, 2, 2, 2, 2));
	public const X86CostEntry[39] cShuffleAVX2 = .(
		.(.Broadcast, .v4f64, 1, 3, 1, 2), .(.Broadcast, .v8f32, 1, 3, 1, 2), .(.Broadcast, .v4i64, 1, 3, 1, 2), .(.Broadcast, .v8i32, 1, 3, 1, 2),
		.(.Broadcast, .v16i16, 1, 3, 1, 2), .(.Broadcast, .v8i16, 1, 3, 1, 1), .(.Broadcast, .v16f16, 1, 3, 1, 2), .(.Broadcast, .v8f16, 1, 3, 1, 1),
		.(.Broadcast, .v32i8, 1, 3, 1, 2), .(.Broadcast, .v16i8, 1, 3, 1, 1), .(.Reverse, .v4f64, 1, 6, 1, 2), .(.Reverse, .v8f32, 2, 7, 2, 4),
		.(.Reverse, .v4i64, 1, 6, 1, 2), .(.Reverse, .v8i32, 2, 7, 2, 4), .(.Reverse, .v16i16, 2, 9, 2, 4), .(.Reverse, .v16f16, 2, 9, 2, 4),
		.(.Reverse, .v32i8, 2, 9, 2, 4), .(.Select, .v16i16, 1, 1, 1, 1), .(.Select, .v16f16, 1, 1, 1, 1), .(.Select, .v32i8, 1, 1, 1, 1),
		.(.Splice, .v8i32, 2, 2, 2, 2), .(.Splice, .v8f32, 2, 2, 2, 2), .(.Splice, .v16i16, 2, 2, 2, 2), .(.Splice, .v16f16, 2, 2, 2, 2),
		.(.Splice, .v32i8, 2, 2, 2, 2), .(.PermuteSingleSrc, .v4f64, 1, 1, 1, 1), .(.PermuteSingleSrc, .v8f32, 1, 1, 1, 1),
		.(.PermuteSingleSrc, .v4i64, 1, 1, 1, 1), .(.PermuteSingleSrc, .v8i32, 1, 1, 1, 1), .(.PermuteSingleSrc, .v16i16, 4, 4, 4, 4),
		.(.PermuteSingleSrc, .v16f16, 4, 4, 4, 4), .(.PermuteSingleSrc, .v32i8, 4, 4, 4, 4), .(.PermuteTwoSrc, .v4f64, 3, 3, 3, 3),
		.(.PermuteTwoSrc, .v8f32, 3, 3, 3, 3), .(.PermuteTwoSrc, .v4i64, 3, 3, 3, 3), .(.PermuteTwoSrc, .v8i32, 3, 3, 3, 3),
		.(.PermuteTwoSrc, .v16i16, 7, 7, 7, 7), .(.PermuteTwoSrc, .v16f16, 7, 7, 7, 7), .(.PermuteTwoSrc, .v32i8, 7, 7, 7, 7));
	public const X86CostEntry[10] cShuffleXOP = .(
		.(.PermuteSingleSrc, .v4f64, 2, 2, 2, 2), .(.PermuteSingleSrc, .v8f32, 2, 2, 2, 2), .(.PermuteSingleSrc, .v4i64, 2, 2, 2, 2),
		.(.PermuteSingleSrc, .v8i32, 2, 2, 2, 2), .(.PermuteSingleSrc, .v16i16, 4, 4, 4, 4), .(.PermuteSingleSrc, .v32i8, 4, 4, 4, 4),
		.(.PermuteTwoSrc, .v16i16, 9, 9, 9, 9), .(.PermuteTwoSrc, .v8i16, 1, 1, 1, 1), .(.PermuteTwoSrc, .v32i8, 9, 9, 9, 9),
		.(.PermuteTwoSrc, .v16i8, 1, 1, 1, 1));
	public const X86CostEntry[14] cShuffleAVX1InLane = .(
		.(.PermuteSingleSrc, .v4f64, 1, 1, 1, 1), .(.PermuteSingleSrc, .v4i64, 1, 1, 1, 1), .(.PermuteSingleSrc, .v8f32, 1, 1, 1, 1),
		.(.PermuteSingleSrc, .v8i32, 1, 1, 1, 1), .(.PermuteSingleSrc, .v16i16, 4, 4, 4, 4), .(.PermuteSingleSrc, .v16f16, 4, 4, 4, 4),
		.(.PermuteSingleSrc, .v32i8, 4, 4, 4, 4), .(.PermuteTwoSrc, .v4f64, 2, 2, 2, 2), .(.PermuteTwoSrc, .v8f32, 2, 2, 2, 2),
		.(.PermuteTwoSrc, .v4i64, 2, 2, 2, 2), .(.PermuteTwoSrc, .v8i32, 2, 2, 2, 2), .(.PermuteTwoSrc, .v16i16, 9, 9, 9, 9),
		.(.PermuteTwoSrc, .v16f16, 9, 9, 9, 9), .(.PermuteTwoSrc, .v32i8, 9, 9, 9, 9));
	public const X86CostEntry[42] cShuffleAVX1 = .(
		.(.Broadcast, .v4f64, 2, 3, 2, 3), .(.Broadcast, .v8f32, 2, 3, 2, 3), .(.Broadcast, .v4i64, 2, 3, 2, 3), .(.Broadcast, .v8i32, 2, 3, 2, 3),
		.(.Broadcast, .v16i16, 2, 3, 3, 4), .(.Broadcast, .v16f16, 2, 3, 3, 4), .(.Broadcast, .v32i8, 3, 4, 3, 6), .(.Reverse, .v4f64, 2, 6, 2, 2),
		.(.Reverse, .v8f32, 2, 7, 2, 4), .(.Reverse, .v4i64, 2, 6, 2, 2), .(.Reverse, .v8i32, 2, 7, 2, 4), .(.Reverse, .v16i16, 2, 9, 5, 5),
		.(.Reverse, .v16f16, 2, 9, 5, 5), .(.Reverse, .v32i8, 2, 9, 5, 5), .(.Select, .v4i64, 1, 1, 1, 1), .(.Select, .v4f64, 1, 1, 1, 1),
		.(.Select, .v8i32, 1, 1, 1, 1), .(.Select, .v8f32, 1, 1, 1, 1), .(.Select, .v16i16, 3, 3, 3, 3), .(.Select, .v16f16, 3, 3, 3, 3),
		.(.Select, .v32i8, 3, 3, 3, 3), .(.Splice, .v4i64, 2, 2, 2, 2), .(.Splice, .v4f64, 2, 2, 2, 2), .(.Splice, .v8i32, 4, 4, 4, 4),
		.(.Splice, .v8f32, 4, 4, 4, 4), .(.Splice, .v16i16, 5, 5, 5, 5), .(.Splice, .v16f16, 5, 5, 5, 5), .(.Splice, .v32i8, 5, 5, 5, 5),
		.(.PermuteSingleSrc, .v4f64, 2, 2, 2, 2), .(.PermuteSingleSrc, .v4i64, 2, 2, 2, 2), .(.PermuteSingleSrc, .v8f32, 4, 4, 4, 4),
		.(.PermuteSingleSrc, .v8i32, 4, 4, 4, 4), .(.PermuteSingleSrc, .v16i16, 8, 8, 8, 8), .(.PermuteSingleSrc, .v16f16, 8, 8, 8, 8),
		.(.PermuteSingleSrc, .v32i8, 8, 8, 8, 8), .(.PermuteTwoSrc, .v4f64, 3, 3, 3, 3), .(.PermuteTwoSrc, .v4i64, 3, 3, 3, 3),
		.(.PermuteTwoSrc, .v8f32, 4, 4, 4, 4), .(.PermuteTwoSrc, .v8i32, 4, 4, 4, 4), .(.PermuteTwoSrc, .v16i16, 15, 15, 15, 15),
		.(.PermuteTwoSrc, .v16f16, 15, 15, 15, 15), .(.PermuteTwoSrc, .v32i8, 15, 15, 15, 15));
	public const X86CostEntry[7] cShuffleSSE41 = .(
		.(.Select, .v2i64, 1, 1, 1, 1), .(.Select, .v2f64, 1, 1, 1, 1), .(.Select, .v4i32, 1, 1, 1, 1), .(.Select, .v4f32, 1, 1, 1, 1),
		.(.Select, .v8i16, 1, 1, 1, 1), .(.Select, .v8f16, 1, 1, 1, 1), .(.Select, .v16i8, 1, 1, 1, 1));
	public const X86CostEntry[20] cShuffleSSSE3 = .(
		.(.Broadcast, .v8i16, 1, 3, 2, 2), .(.Broadcast, .v8f16, 1, 3, 2, 2), .(.Broadcast, .v16i8, 1, 3, 2, 2), .(.Reverse, .v8i16, 1, 2, 1, 2),
		.(.Reverse, .v8f16, 1, 2, 1, 2), .(.Reverse, .v16i8, 1, 2, 1, 2), .(.Select, .v8i16, 3, 3, 3, 3), .(.Select, .v8f16, 3, 3, 3, 3),
		.(.Select, .v16i8, 3, 3, 3, 3), .(.Splice, .v4i32, 1, 1, 1, 1), .(.Splice, .v4f32, 1, 1, 1, 1), .(.Splice, .v8i16, 1, 1, 1, 1),
		.(.Splice, .v8f16, 1, 1, 1, 1), .(.Splice, .v16i8, 1, 1, 1, 1), .(.PermuteSingleSrc, .v8i16, 1, 1, 1, 1), .(.PermuteSingleSrc, .v8f16, 1, 1, 1, 1),
		.(.PermuteSingleSrc, .v16i8, 1, 1, 1, 1), .(.PermuteTwoSrc, .v8i16, 3, 3, 3, 3), .(.PermuteTwoSrc, .v8f16, 3, 3, 3, 3),
		.(.PermuteTwoSrc, .v16i8, 3, 3, 3, 3));
	public const X86CostEntry[36] cShuffleSSE2 = .(
		.(.Broadcast, .v2f64, 1, 1, 1, 1), .(.Broadcast, .v2i64, 1, 1, 1, 1), .(.Broadcast, .v4i32, 1, 1, 1, 1), .(.Broadcast, .v8i16, 1, 2, 2, 2),
		.(.Broadcast, .v8f16, 1, 2, 2, 2), .(.Broadcast, .v16i8, 2, 3, 3, 4), .(.Reverse, .v2f64, 1, 1, 1, 1), .(.Reverse, .v2i64, 1, 1, 1, 1),
		.(.Reverse, .v4i32, 1, 1, 1, 1), .(.Reverse, .v8i16, 2, 3, 3, 3), .(.Reverse, .v8f16, 2, 3, 3, 3), .(.Reverse, .v16i8, 5, 6, 11, 11),
		.(.Select, .v2i64, 1, 1, 1, 1), .(.Select, .v2f64, 1, 1, 1, 1), .(.Select, .v4i32, 2, 2, 2, 2), .(.Select, .v8i16, 3, 3, 3, 3),
		.(.Select, .v8f16, 3, 3, 3, 3), .(.Select, .v16i8, 3, 3, 3, 3), .(.Splice, .v2i64, 1, 1, 1, 1), .(.Splice, .v2f64, 1, 1, 1, 1),
		.(.Splice, .v4i32, 2, 2, 2, 2), .(.Splice, .v8i16, 3, 3, 3, 3), .(.Splice, .v8f16, 3, 3, 3, 3), .(.Splice, .v16i8, 3, 3, 3, 3),
		.(.PermuteSingleSrc, .v2f64, 1, 1, 1, 1), .(.PermuteSingleSrc, .v2i64, 1, 1, 1, 1), .(.PermuteSingleSrc, .v4i32, 1, 1, 1, 1),
		.(.PermuteSingleSrc, .v8i16, 3, 5, 5, 5), .(.PermuteSingleSrc, .v8f16, 3, 5, 5, 5), .(.PermuteSingleSrc, .v16i8, 8, 10, 10, 10),
		.(.PermuteTwoSrc, .v2f64, 1, 1, 1, 1), .(.PermuteTwoSrc, .v2i64, 1, 1, 1, 1), .(.PermuteTwoSrc, .v4i32, 2, 2, 2, 2),
		.(.PermuteTwoSrc, .v8i16, 6, 8, 8, 8), .(.PermuteTwoSrc, .v8f16, 6, 8, 8, 8), .(.PermuteTwoSrc, .v16i8, 11, 13, 13, 13));
	public const X86CostEntry[1] cShuffleSSE3BroadcastLoad = .(
		.(.Broadcast, .v2f64, 0));
	public const X86CostEntry[6] cShuffleSSE1 = .(
		.(.Broadcast, .v4f32, 1, 1, 1, 1), .(.Reverse, .v4f32, 1, 1, 1, 1), .(.Select, .v4f32, 2, 2, 2, 2), .(.Splice, .v4f32, 2, 2, 2, 2),
		.(.PermuteSingleSrc, .v4f32, 1, 1, 1, 1), .(.PermuteTwoSrc, .v4f32, 2, 2, 2, 2));

	public const X86CostEntry[7] cCmpSelSLM = .(
		.(.SETCC, .v2i64, 2, 5, 1, 2), .(.SELECT, .v2f64, 4, 4, 1, 3), .(.SELECT, .v4f32, 4, 4, 1, 3), .(.SELECT, .v2i64, 4, 4, 1, 3),
		.(.SELECT, .v8i32, 4, 4, 1, 3), .(.SELECT, .v8i16, 4, 4, 1, 3), .(.SELECT, .v16i8, 4, 4, 1, 3));
	public const X86CostEntry[6] cCmpSelAVX512BW = .(
		.(.SETCC, .v32i16, 1, 1, 1, 1), .(.SETCC, .v16i16, 1, 1, 1, 1), .(.SETCC, .v64i8, 1, 1, 1, 1), .(.SETCC, .v32i8, 1, 1, 1, 1),
		.(.SELECT, .v32i16, 1, 1, 1, 1), .(.SELECT, .v64i8, 1, 1, 1, 1));
	public const X86CostEntry[31] cCmpSelAVX512 = .(
		.(.SETCC, .v8f64, 1, 4, 1, 1), .(.SETCC, .v4f64, 1, 4, 1, 1), .(.SETCC, .v16f32, 1, 4, 1, 1), .(.SETCC, .v8f32, 1, 4, 1, 1),
		.(.SETCC, .v8i64, 1, 1, 1, 1), .(.SETCC, .v4i64, 1, 1, 1, 1), .(.SETCC, .v2i64, 1, 1, 1, 1), .(.SETCC, .v16i32, 1, 1, 1, 1),
		.(.SETCC, .v8i32, 1, 1, 1, 1), .(.SETCC, .v32i16, 3, 7, 5, 5), .(.SETCC, .v64i8, 3, 7, 5, 5), .(.SELECT, .v8i64, 1, 1, 1, 1),
		.(.SELECT, .v4i64, 1, 1, 1, 1), .(.SELECT, .v2i64, 1, 1, 1, 1), .(.SELECT, .v16i32, 1, 1, 1, 1), .(.SELECT, .v8i32, 1, 1, 1, 1),
		.(.SELECT, .v4i32, 1, 1, 1, 1), .(.SELECT, .v8f64, 1, 1, 1, 1), .(.SELECT, .v4f64, 1, 1, 1, 1), .(.SELECT, .v2f64, 1, 1, 1, 1),
		.(.SELECT, .f64, 1, 1, 1, 1), .(.SELECT, .v16f32, 1, 1, 1, 1), .(.SELECT, .v8f32, 1, 1, 1, 1), .(.SELECT, .v4f32, 1, 1, 1, 1),
		.(.SELECT, .f32, 1, 1, 1, 1), .(.SELECT, .v32i16, 2, 2, 4, 4), .(.SELECT, .v16i16, 1, 1, 1, 1), .(.SELECT, .v8i16, 1, 1, 1, 1),
		.(.SELECT, .v64i8, 2, 2, 4, 4), .(.SELECT, .v32i8, 1, 1, 1, 1), .(.SELECT, .v16i8, 1, 1, 1, 1));
	public const X86CostEntry[16] cCmpSelAVX2 = .(
		.(.SETCC, .v4f64, 1, 4, 1, 2), .(.SETCC, .v2f64, 1, 4, 1, 1), .(.SETCC, .f64, 1, 4, 1, 1), .(.SETCC, .v8f32, 1, 4, 1, 2),
		.(.SETCC, .v4f32, 1, 4, 1, 1), .(.SETCC, .f32, 1, 4, 1, 1), .(.SETCC, .v4i64, 1, 1, 1, 2), .(.SETCC, .v8i32, 1, 1, 1, 2),
		.(.SETCC, .v16i16, 1, 1, 1, 2), .(.SETCC, .v32i8, 1, 1, 1, 2), .(.SELECT, .v4f64, 2, 2, 1, 2), .(.SELECT, .v8f32, 2, 2, 1, 2),
		.(.SELECT, .v4i64, 2, 2, 1, 2), .(.SELECT, .v8i32, 2, 2, 1, 2), .(.SELECT, .v16i16, 2, 2, 1, 2), .(.SELECT, .v32i8, 2, 2, 1, 2));
	public const X86CostEntry[2] cCmpSelXOP = .(
		.(.SETCC, .v4i64, 4, 2, 5, 6), .(.SETCC, .v2i64, 1, 1, 1, 1));
	public const X86CostEntry[16] cCmpSelAVX1 = .(
		.(.SETCC, .v4f64, 2, 3, 1, 2), .(.SETCC, .v2f64, 1, 3, 1, 1), .(.SETCC, .f64, 1, 3, 1, 1), .(.SETCC, .v8f32, 2, 3, 1, 2),
		.(.SETCC, .v4f32, 1, 3, 1, 1), .(.SETCC, .f32, 1, 3, 1, 1), .(.SETCC, .v4i64, 4, 2, 5, 6), .(.SETCC, .v8i32, 4, 2, 5, 6),
		.(.SETCC, .v16i16, 4, 2, 5, 6), .(.SETCC, .v32i8, 4, 2, 5, 6), .(.SELECT, .v4f64, 3, 3, 1, 2), .(.SELECT, .v8f32, 3, 3, 1, 2),
		.(.SELECT, .v4i64, 3, 3, 1, 2), .(.SELECT, .v8i32, 3, 3, 1, 2), .(.SELECT, .v16i16, 3, 3, 3, 3), .(.SELECT, .v32i8, 3, 3, 3, 3));
	public const X86CostEntry[1] cCmpSelSSE42 = .(
		.(.SETCC, .v2i64, 1, 2, 1, 2));
	public const X86CostEntry[10] cCmpSelSSE41 = .(
		.(.SETCC, .v2f64, 1, 5, 1, 1), .(.SETCC, .v4f32, 1, 5, 1, 1), .(.SELECT, .v2f64, 2, 2, 1, 2), .(.SELECT, .f64, 2, 2, 1, 2),
		.(.SELECT, .v4f32, 2, 2, 1, 2), .(.SELECT, .f32, 2, 2, 1, 2), .(.SELECT, .v2i64, 2, 2, 1, 2), .(.SELECT, .v4i32, 2, 2, 1, 2),
		.(.SELECT, .v8i16, 2, 2, 1, 2), .(.SELECT, .v16i8, 2, 2, 1, 2));
	public const X86CostEntry[12] cCmpSelSSE2 = .(
		.(.SETCC, .v2f64, 2, 5, 1, 1), .(.SETCC, .f64, 1, 5, 1, 1), .(.SETCC, .v2i64, 5, 4, 5, 5), .(.SETCC, .v4i32, 1, 1, 1, 1),
		.(.SETCC, .v8i16, 1, 1, 1, 1), .(.SETCC, .v16i8, 1, 1, 1, 1), .(.SELECT, .v2f64, 2, 2, 3, 3), .(.SELECT, .f64, 2, 2, 3, 3),
		.(.SELECT, .v2i64, 2, 2, 3, 3), .(.SELECT, .v4i32, 2, 2, 3, 3), .(.SELECT, .v8i16, 2, 2, 3, 3), .(.SELECT, .v16i8, 2, 2, 3, 3));
	public const X86CostEntry[4] cCmpSelSSE1 = .(
		.(.SETCC, .v4f32, 2, 5, 1, 1), .(.SETCC, .f32, 1, 5, 1, 1), .(.SELECT, .v4f32, 2, 2, 3, 3), .(.SELECT, .f32, 2, 2, 3, 3));
}
