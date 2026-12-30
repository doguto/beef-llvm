// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Port of the cost tables in llvm/lib/Target/X86/X86TargetTransformInfo.cpp (intrinsics)
using System;
using BeefLLVM.CodeGen;

namespace BeefLLVM.Target;

extension X86CostTables
{
	public const X86CostEntry[18] cIntrinsicAVX512VBMI2 = .(
		.(.FSHL, .v8i64, 1, 1, 1, 1), .(.FSHL, .v4i64, 1, 1, 1, 1), .(.FSHL, .v2i64, 1, 1, 1, 1), .(.FSHL, .v16i32, 1, 1, 1, 1), .(.FSHL, .v8i32, 1, 1, 1, 1),
		.(.FSHL, .v4i32, 1, 1, 1, 1), .(.FSHL, .v32i16, 1, 1, 1, 1), .(.FSHL, .v16i16, 1, 1, 1, 1), .(.FSHL, .v8i16, 1, 1, 1, 1),
		.(.ROTL, .v32i16, 1, 1, 1, 1), .(.ROTL, .v16i16, 1, 1, 1, 1), .(.ROTL, .v8i16, 1, 1, 1, 1), .(.ROTR, .v32i16, 1, 1, 1, 1),
		.(.ROTR, .v16i16, 1, 1, 1, 1), .(.ROTR, .v8i16, 1, 1, 1, 1), .(.VROTLI, .v32i16, 1, 1, 1, 1), .(.VROTLI, .v16i16, 1, 1, 1, 1),
		.(.VROTLI, .v8i16, 1, 1, 1, 1));
	public const X86CostEntry[6] cIntrinsicAVX512BITALG = .(
		.(.CTPOP, .v32i16, 1, 1, 1, 1), .(.CTPOP, .v64i8, 1, 1, 1, 1), .(.CTPOP, .v16i16, 1, 1, 1, 1), .(.CTPOP, .v32i8, 1, 1, 1, 1),
		.(.CTPOP, .v8i16, 1, 1, 1, 1), .(.CTPOP, .v16i8, 1, 1, 1, 1));
	public const X86CostEntry[6] cIntrinsicAVX512VPOPCNTDQ = .(
		.(.CTPOP, .v8i64, 1, 1, 1, 1), .(.CTPOP, .v16i32, 1, 1, 1, 1), .(.CTPOP, .v4i64, 1, 1, 1, 1), .(.CTPOP, .v8i32, 1, 1, 1, 1),
		.(.CTPOP, .v2i64, 1, 1, 1, 1), .(.CTPOP, .v4i32, 1, 1, 1, 1));
	public const X86CostEntry[18] cIntrinsicAVX512CD = .(
		.(.CTLZ, .v8i64, 1, 5, 1, 1), .(.CTLZ, .v16i32, 1, 5, 1, 1), .(.CTLZ, .v32i16, 18, 27, 23, 27), .(.CTLZ, .v64i8, 3, 16, 9, 11),
		.(.CTLZ, .v4i64, 1, 5, 1, 1), .(.CTLZ, .v8i32, 1, 5, 1, 1), .(.CTLZ, .v16i16, 8, 19, 11, 13), .(.CTLZ, .v32i8, 2, 11, 9, 10),
		.(.CTLZ, .v2i64, 1, 5, 1, 1), .(.CTLZ, .v4i32, 1, 5, 1, 1), .(.CTLZ, .v8i16, 3, 15, 4, 6), .(.CTLZ, .v16i8, 2, 10, 9, 10),
		.(.CTTZ, .v8i64, 2, 8, 6, 7), .(.CTTZ, .v16i32, 2, 8, 6, 7), .(.CTTZ, .v4i64, 1, 8, 6, 6), .(.CTTZ, .v8i32, 1, 8, 6, 6), .(.CTTZ, .v2i64, 1, 8, 6, 6),
		.(.CTTZ, .v4i32, 1, 8, 6, 6));
	public const X86CostEntry[83] cIntrinsicAVX512BW = .(
		.(.ABS, .v32i16, 1, 1, 1, 1), .(.ABS, .v64i8, 1, 1, 1, 1), .(.BITREVERSE, .v2i64, 3, 10, 10, 11), .(.BITREVERSE, .v4i64, 3, 11, 10, 11),
		.(.BITREVERSE, .v8i64, 3, 12, 10, 14), .(.BITREVERSE, .v4i32, 3, 10, 10, 11), .(.BITREVERSE, .v8i32, 3, 11, 10, 11),
		.(.BITREVERSE, .v16i32, 3, 12, 10, 14), .(.BITREVERSE, .v8i16, 3, 10, 10, 11), .(.BITREVERSE, .v16i16, 3, 11, 10, 11),
		.(.BITREVERSE, .v32i16, 3, 12, 10, 14), .(.BITREVERSE, .v16i8, 2, 5, 9, 9), .(.BITREVERSE, .v32i8, 2, 5, 9, 9), .(.BITREVERSE, .v64i8, 2, 5, 9, 12),
		.(.BSWAP, .v2i64, 1, 1, 1, 2), .(.BSWAP, .v4i64, 1, 1, 1, 2), .(.BSWAP, .v8i64, 1, 1, 1, 2), .(.BSWAP, .v4i32, 1, 1, 1, 2),
		.(.BSWAP, .v8i32, 1, 1, 1, 2), .(.BSWAP, .v16i32, 1, 1, 1, 2), .(.BSWAP, .v8i16, 1, 1, 1, 2), .(.BSWAP, .v16i16, 1, 1, 1, 2),
		.(.BSWAP, .v32i16, 1, 1, 1, 2), .(.CTLZ, .v8i64, 8, 22, 23, 23), .(.CTLZ, .v16i32, 8, 23, 25, 25), .(.CTLZ, .v32i16, 4, 15, 15, 16),
		.(.CTLZ, .v64i8, 3, 12, 10, 9), .(.CTPOP, .v2i64, 3, 7, 10, 10), .(.CTPOP, .v4i64, 3, 7, 10, 10), .(.CTPOP, .v8i64, 3, 8, 10, 12),
		.(.CTPOP, .v4i32, 7, 11, 14, 14), .(.CTPOP, .v8i32, 7, 11, 14, 14), .(.CTPOP, .v16i32, 7, 12, 14, 16), .(.CTPOP, .v8i16, 2, 7, 11, 11),
		.(.CTPOP, .v16i16, 2, 7, 11, 11), .(.CTPOP, .v32i16, 3, 7, 11, 13), .(.CTPOP, .v16i8, 2, 4, 8, 8), .(.CTPOP, .v32i8, 2, 4, 8, 8),
		.(.CTPOP, .v64i8, 2, 5, 8, 10), .(.CTTZ, .v8i16, 3, 9, 14, 14), .(.CTTZ, .v16i16, 3, 9, 14, 14), .(.CTTZ, .v32i16, 3, 10, 14, 16),
		.(.CTTZ, .v16i8, 2, 6, 11, 11), .(.CTTZ, .v32i8, 2, 6, 11, 11), .(.CTTZ, .v64i8, 3, 7, 11, 13), .(.ROTL, .v32i16, 2, 8, 6, 8),
		.(.ROTL, .v16i16, 2, 8, 6, 7), .(.ROTL, .v8i16, 2, 7, 6, 7), .(.ROTL, .v64i8, 5, 6, 11, 12), .(.ROTL, .v32i8, 5, 15, 7, 10),
		.(.ROTL, .v16i8, 5, 15, 7, 10), .(.ROTR, .v32i16, 2, 8, 6, 8), .(.ROTR, .v16i16, 2, 8, 6, 7), .(.ROTR, .v8i16, 2, 7, 6, 7),
		.(.ROTR, .v64i8, 5, 6, 12, 14), .(.ROTR, .v32i8, 5, 14, 6, 9), .(.ROTR, .v16i8, 5, 14, 6, 9), .(.VROTLI, .v32i16, 2, 5, 3, 3),
		.(.VROTLI, .v16i16, 1, 5, 3, 3), .(.VROTLI, .v8i16, 1, 5, 3, 3), .(.VROTLI, .v64i8, 2, 9, 3, 4), .(.VROTLI, .v32i8, 1, 9, 3, 4),
		.(.VROTLI, .v16i8, 1, 8, 3, 4), .(.SADDSAT, .v32i16, 1, 1, 1, 1), .(.SADDSAT, .v64i8, 1, 1, 1, 1), .(.SMAX, .v32i16, 1, 1, 1, 1),
		.(.SMAX, .v64i8, 1, 1, 1, 1), .(.SMIN, .v32i16, 1, 1, 1, 1), .(.SMIN, .v64i8, 1, 1, 1, 1), .(.SMULO, .v32i16, 3, 6, 4, 4),
		.(.SMULO, .v64i8, 8, 21, 17, 18), .(.UMULO, .v32i16, 2, 5, 3, 3), .(.UMULO, .v64i8, 8, 15, 15, 16), .(.SSUBSAT, .v32i16, 1, 1, 1, 1),
		.(.SSUBSAT, .v64i8, 1, 1, 1, 1), .(.UADDSAT, .v32i16, 1, 1, 1, 1), .(.UADDSAT, .v64i8, 1, 1, 1, 1), .(.UMAX, .v32i16, 1, 1, 1, 1),
		.(.UMAX, .v64i8, 1, 1, 1, 1), .(.UMIN, .v32i16, 1, 1, 1, 1), .(.UMIN, .v64i8, 1, 1, 1, 1), .(.USUBSAT, .v32i16, 1, 1, 1, 1),
		.(.USUBSAT, .v64i8, 1, 1, 1, 1));
	public const X86CostEntry[125] cIntrinsicAVX512 = .(
		.(.ABS, .v8i64, 1, 1, 1, 1), .(.ABS, .v4i64, 1, 1, 1, 1), .(.ABS, .v2i64, 1, 1, 1, 1), .(.ABS, .v16i32, 1, 1, 1, 1), .(.ABS, .v8i32, 1, 1, 1, 1),
		.(.ABS, .v32i16, 2, 7, 4, 4), .(.ABS, .v16i16, 1, 1, 1, 1), .(.ABS, .v64i8, 2, 7, 4, 4), .(.ABS, .v32i8, 1, 1, 1, 1),
		.(.BITREVERSE, .v8i64, 9, 13, 20, 20), .(.BITREVERSE, .v16i32, 9, 13, 20, 20), .(.BITREVERSE, .v32i16, 9, 13, 20, 20),
		.(.BITREVERSE, .v64i8, 6, 11, 17, 17), .(.BSWAP, .v8i64, 4, 7, 5, 5), .(.BSWAP, .v16i32, 4, 7, 5, 5), .(.BSWAP, .v32i16, 4, 7, 5, 5),
		.(.CTLZ, .v8i64, 10, 28, 32, 32), .(.CTLZ, .v16i32, 12, 30, 38, 38), .(.CTLZ, .v32i16, 8, 15, 29, 29), .(.CTLZ, .v64i8, 6, 11, 19, 19),
		.(.CTPOP, .v8i64, 16, 16, 19, 19), .(.CTPOP, .v16i32, 24, 19, 27, 27), .(.CTPOP, .v32i16, 18, 15, 22, 22), .(.CTPOP, .v64i8, 12, 11, 16, 16),
		.(.CTTZ, .v8i64, 2, 8, 6, 7), .(.CTTZ, .v16i32, 2, 8, 6, 7), .(.CTTZ, .v32i16, 7, 17, 27, 27), .(.CTTZ, .v64i8, 6, 13, 21, 21),
		.(.ROTL, .v8i64, 1, 1, 1, 1), .(.ROTL, .v4i64, 1, 1, 1, 1), .(.ROTL, .v2i64, 1, 1, 1, 1), .(.ROTL, .v16i32, 1, 1, 1, 1), .(.ROTL, .v8i32, 1, 1, 1, 1),
		.(.ROTL, .v4i32, 1, 1, 1, 1), .(.ROTR, .v8i64, 1, 1, 1, 1), .(.ROTR, .v4i64, 1, 1, 1, 1), .(.ROTR, .v2i64, 1, 1, 1, 1), .(.ROTR, .v16i32, 1, 1, 1, 1),
		.(.ROTR, .v8i32, 1, 1, 1, 1), .(.ROTR, .v4i32, 1, 1, 1, 1), .(.VROTLI, .v8i64, 1, 1, 1, 1), .(.VROTLI, .v4i64, 1, 1, 1, 1),
		.(.VROTLI, .v2i64, 1, 1, 1, 1), .(.VROTLI, .v16i32, 1, 1, 1, 1), .(.VROTLI, .v8i32, 1, 1, 1, 1), .(.VROTLI, .v4i32, 1, 1, 1, 1),
		.(.SADDSAT, .v2i64, 3, 3, 8, 9), .(.SADDSAT, .v4i64, 2, 2, 6, 7), .(.SADDSAT, .v8i64, 3, 3, 6, 7), .(.SADDSAT, .v4i32, 2, 2, 6, 7),
		.(.SADDSAT, .v8i32, 2, 2, 6, 7), .(.SADDSAT, .v16i32, 3, 3, 6, 7), .(.SADDSAT, .v32i16, 2, 2, 2, 2), .(.SADDSAT, .v64i8, 2, 2, 2, 2),
		.(.SMAX, .v8i64, 1, 3, 1, 1), .(.SMAX, .v16i32, 1, 1, 1, 1), .(.SMAX, .v32i16, 3, 7, 5, 5), .(.SMAX, .v64i8, 3, 7, 5, 5), .(.SMAX, .v4i64, 1, 3, 1, 1),
		.(.SMAX, .v2i64, 1, 3, 1, 1), .(.SMIN, .v8i64, 1, 3, 1, 1), .(.SMIN, .v16i32, 1, 1, 1, 1), .(.SMIN, .v32i16, 3, 7, 5, 5), .(.SMIN, .v64i8, 3, 7, 5, 5),
		.(.SMIN, .v4i64, 1, 3, 1, 1), .(.SMIN, .v2i64, 1, 3, 1, 1), .(.SMULO, .v8i64, 44, 44, 81, 93), .(.SMULO, .v16i32, 5, 12, 9, 11),
		.(.SMULO, .v32i16, 6, 12, 17, 17), .(.SMULO, .v64i8, 22, 28, 42, 42), .(.SSUBSAT, .v2i64, 2, 13, 9, 10), .(.SSUBSAT, .v4i64, 2, 15, 7, 8),
		.(.SSUBSAT, .v8i64, 2, 14, 7, 8), .(.SSUBSAT, .v4i32, 2, 14, 7, 8), .(.SSUBSAT, .v8i32, 2, 15, 7, 8), .(.SSUBSAT, .v16i32, 2, 14, 7, 8),
		.(.SSUBSAT, .v32i16, 2, 2, 2, 2), .(.SSUBSAT, .v64i8, 2, 2, 2, 2), .(.UMAX, .v8i64, 1, 3, 1, 1), .(.UMAX, .v16i32, 1, 1, 1, 1),
		.(.UMAX, .v32i16, 3, 7, 5, 5), .(.UMAX, .v64i8, 3, 7, 5, 5), .(.UMAX, .v4i64, 1, 3, 1, 1), .(.UMAX, .v2i64, 1, 3, 1, 1), .(.UMIN, .v8i64, 1, 3, 1, 1),
		.(.UMIN, .v16i32, 1, 1, 1, 1), .(.UMIN, .v32i16, 3, 7, 5, 5), .(.UMIN, .v64i8, 3, 7, 5, 5), .(.UMIN, .v4i64, 1, 3, 1, 1), .(.UMIN, .v2i64, 1, 3, 1, 1),
		.(.UMULO, .v8i64, 52, 52, 95, 104), .(.UMULO, .v16i32, 5, 12, 8, 10), .(.UMULO, .v32i16, 5, 13, 16, 16), .(.UMULO, .v64i8, 18, 24, 30, 30),
		.(.UADDSAT, .v2i64, 1, 4, 4, 4), .(.UADDSAT, .v4i64, 1, 4, 4, 4), .(.UADDSAT, .v8i64, 1, 4, 4, 4), .(.UADDSAT, .v4i32, 1, 2, 4, 4),
		.(.UADDSAT, .v8i32, 1, 2, 4, 4), .(.UADDSAT, .v16i32, 2, 2, 4, 4), .(.UADDSAT, .v32i16, 2, 2, 2, 2), .(.UADDSAT, .v64i8, 2, 2, 2, 2),
		.(.USUBSAT, .v2i64, 1, 4, 2, 2), .(.USUBSAT, .v4i64, 1, 4, 2, 2), .(.USUBSAT, .v8i64, 1, 4, 2, 2), .(.USUBSAT, .v8i32, 1, 2, 2, 2),
		.(.USUBSAT, .v16i32, 1, 2, 2, 2), .(.USUBSAT, .v32i16, 2, 2, 2, 2), .(.USUBSAT, .v64i8, 2, 2, 2, 2), .(.FMAXNUM, .f32, 2, 2, 3, 3),
		.(.FMAXNUM, .v4f32, 1, 1, 3, 3), .(.FMAXNUM, .v8f32, 2, 2, 3, 3), .(.FMAXNUM, .v16f32, 4, 4, 3, 3), .(.FMAXNUM, .f64, 2, 2, 3, 3),
		.(.FMAXNUM, .v2f64, 1, 1, 3, 3), .(.FMAXNUM, .v4f64, 2, 2, 3, 3), .(.FMAXNUM, .v8f64, 3, 3, 3, 3), .(.FSQRT, .f32, 3, 12, 1, 1),
		.(.FSQRT, .v4f32, 3, 12, 1, 1), .(.FSQRT, .v8f32, 6, 12, 1, 1), .(.FSQRT, .v16f32, 12, 20, 1, 3), .(.FSQRT, .f64, 6, 18, 1, 1),
		.(.FSQRT, .v2f64, 6, 18, 1, 1), .(.FSQRT, .v4f64, 12, 18, 1, 1), .(.FSQRT, .v8f64, 24, 32, 1, 3));
	public const X86CostEntry[36] cIntrinsicXOP = .(
		.(.BITREVERSE, .v4i64, 3, 6, 5, 6), .(.BITREVERSE, .v8i32, 3, 6, 5, 6), .(.BITREVERSE, .v16i16, 3, 6, 5, 6), .(.BITREVERSE, .v32i8, 3, 6, 5, 6),
		.(.BITREVERSE, .v2i64, 2, 7, 1, 1), .(.BITREVERSE, .v4i32, 2, 7, 1, 1), .(.BITREVERSE, .v8i16, 2, 7, 1, 1), .(.BITREVERSE, .v16i8, 2, 7, 1, 1),
		.(.BITREVERSE, .i64, 2, 2, 3, 4), .(.BITREVERSE, .i32, 2, 2, 3, 4), .(.BITREVERSE, .i16, 2, 2, 3, 4), .(.BITREVERSE, .i8, 2, 2, 3, 4),
		.(.ROTL, .v4i64, 4, 7, 5, 6), .(.ROTL, .v8i32, 4, 7, 5, 6), .(.ROTL, .v16i16, 4, 7, 5, 6), .(.ROTL, .v32i8, 4, 7, 5, 6), .(.ROTL, .v2i64, 1, 3, 1, 1),
		.(.ROTL, .v4i32, 1, 3, 1, 1), .(.ROTL, .v8i16, 1, 3, 1, 1), .(.ROTL, .v16i8, 1, 3, 1, 1), .(.ROTR, .v4i64, 4, 7, 8, 9), .(.ROTR, .v8i32, 4, 7, 8, 9),
		.(.ROTR, .v16i16, 4, 7, 8, 9), .(.ROTR, .v32i8, 4, 7, 8, 9), .(.ROTR, .v2i64, 1, 3, 3, 3), .(.ROTR, .v4i32, 1, 3, 3, 3), .(.ROTR, .v8i16, 1, 3, 3, 3),
		.(.ROTR, .v16i8, 1, 3, 3, 3), .(.VROTLI, .v4i64, 4, 7, 5, 6), .(.VROTLI, .v8i32, 4, 7, 5, 6), .(.VROTLI, .v16i16, 4, 7, 5, 6),
		.(.VROTLI, .v32i8, 4, 7, 5, 6), .(.VROTLI, .v2i64, 1, 3, 1, 1), .(.VROTLI, .v4i32, 1, 3, 1, 1), .(.VROTLI, .v8i16, 1, 3, 1, 1),
		.(.VROTLI, .v16i8, 1, 3, 1, 1));
	public const X86CostEntry[116] cIntrinsicAVX2 = .(
		.(.ABS, .v2i64, 2, 4, 3, 5), .(.ABS, .v4i64, 2, 4, 3, 5), .(.ABS, .v4i32, 1, 1, 1, 1), .(.ABS, .v8i32, 1, 1, 1, 2), .(.ABS, .v8i16, 1, 1, 1, 1),
		.(.ABS, .v16i16, 1, 1, 1, 2), .(.ABS, .v16i8, 1, 1, 1, 1), .(.ABS, .v32i8, 1, 1, 1, 2), .(.BITREVERSE, .v2i64, 3, 11, 10, 11),
		.(.BITREVERSE, .v4i64, 5, 11, 10, 17), .(.BITREVERSE, .v4i32, 3, 11, 10, 11), .(.BITREVERSE, .v8i32, 5, 11, 10, 17),
		.(.BITREVERSE, .v8i16, 3, 11, 10, 11), .(.BITREVERSE, .v16i16, 5, 11, 10, 17), .(.BITREVERSE, .v16i8, 3, 6, 9, 9), .(.BITREVERSE, .v32i8, 4, 5, 9, 15),
		.(.BSWAP, .v2i64, 1, 2, 1, 2), .(.BSWAP, .v4i64, 1, 3, 1, 2), .(.BSWAP, .v4i32, 1, 2, 1, 2), .(.BSWAP, .v8i32, 1, 3, 1, 2),
		.(.BSWAP, .v8i16, 1, 2, 1, 2), .(.BSWAP, .v16i16, 1, 3, 1, 2), .(.CTLZ, .v2i64, 7, 18, 24, 25), .(.CTLZ, .v4i64, 14, 18, 24, 44),
		.(.CTLZ, .v4i32, 5, 16, 19, 20), .(.CTLZ, .v8i32, 10, 16, 19, 34), .(.CTLZ, .v8i16, 4, 13, 14, 15), .(.CTLZ, .v16i16, 6, 14, 14, 24),
		.(.CTLZ, .v16i8, 3, 12, 9, 10), .(.CTLZ, .v32i8, 4, 12, 9, 14), .(.CTPOP, .v2i64, 3, 9, 10, 10), .(.CTPOP, .v4i64, 4, 9, 10, 14),
		.(.CTPOP, .v4i32, 7, 12, 14, 14), .(.CTPOP, .v8i32, 7, 12, 14, 18), .(.CTPOP, .v8i16, 3, 7, 11, 11), .(.CTPOP, .v16i16, 6, 8, 11, 18),
		.(.CTPOP, .v16i8, 2, 5, 8, 8), .(.CTPOP, .v32i8, 3, 5, 8, 12), .(.CTTZ, .v2i64, 4, 11, 13, 13), .(.CTTZ, .v4i64, 5, 11, 13, 20),
		.(.CTTZ, .v4i32, 7, 14, 17, 17), .(.CTTZ, .v8i32, 7, 15, 17, 24), .(.CTTZ, .v8i16, 4, 9, 14, 14), .(.CTTZ, .v16i16, 6, 9, 14, 24),
		.(.CTTZ, .v16i8, 3, 7, 11, 11), .(.CTTZ, .v32i8, 5, 7, 11, 18), .(.SADDSAT, .v2i64, 4, 13, 8, 11), .(.SADDSAT, .v4i64, 3, 10, 8, 12),
		.(.SADDSAT, .v4i32, 2, 6, 7, 9), .(.SADDSAT, .v8i32, 4, 6, 7, 13), .(.SADDSAT, .v16i16, 1, 1, 1, 2), .(.SADDSAT, .v32i8, 1, 1, 1, 2),
		.(.SMAX, .v2i64, 2, 7, 2, 3), .(.SMAX, .v4i64, 2, 7, 2, 3), .(.SMAX, .v8i32, 1, 1, 1, 2), .(.SMAX, .v16i16, 1, 1, 1, 2), .(.SMAX, .v32i8, 1, 1, 1, 2),
		.(.SMIN, .v2i64, 2, 7, 2, 3), .(.SMIN, .v4i64, 2, 7, 2, 3), .(.SMIN, .v8i32, 1, 1, 1, 2), .(.SMIN, .v16i16, 1, 1, 1, 2), .(.SMIN, .v32i8, 1, 1, 1, 2),
		.(.SMULO, .v4i64, 20, 20, 33, 37), .(.SMULO, .v2i64, 8, 8, 13, 15), .(.SMULO, .v8i32, 8, 20, 13, 24), .(.SMULO, .v4i32, 5, 15, 11, 12),
		.(.SMULO, .v16i16, 4, 14, 8, 14), .(.SMULO, .v8i16, 3, 9, 6, 6), .(.SMULO, .v32i8, 9, 15, 18, 35), .(.SMULO, .v16i8, 6, 22, 14, 21),
		.(.SSUBSAT, .v2i64, 4, 13, 9, 13), .(.SSUBSAT, .v4i64, 4, 15, 9, 13), .(.SSUBSAT, .v4i32, 3, 14, 9, 11), .(.SSUBSAT, .v8i32, 4, 15, 9, 16),
		.(.SSUBSAT, .v16i16, 1, 1, 1, 2), .(.SSUBSAT, .v32i8, 1, 1, 1, 2), .(.UADDSAT, .v2i64, 2, 8, 6, 6), .(.UADDSAT, .v4i64, 3, 8, 6, 10),
		.(.UADDSAT, .v8i32, 2, 2, 4, 8), .(.UADDSAT, .v16i16, 1, 1, 1, 2), .(.UADDSAT, .v32i8, 1, 1, 1, 2), .(.UMAX, .v2i64, 2, 8, 5, 6),
		.(.UMAX, .v4i64, 2, 8, 5, 8), .(.UMAX, .v8i32, 1, 1, 1, 2), .(.UMAX, .v16i16, 1, 1, 1, 2), .(.UMAX, .v32i8, 1, 1, 1, 2), .(.UMIN, .v2i64, 2, 8, 5, 6),
		.(.UMIN, .v4i64, 2, 8, 5, 8), .(.UMIN, .v8i32, 1, 1, 1, 2), .(.UMIN, .v16i16, 1, 1, 1, 2), .(.UMIN, .v32i8, 1, 1, 1, 2),
		.(.UMULO, .v4i64, 24, 24, 39, 43), .(.UMULO, .v2i64, 10, 10, 15, 19), .(.UMULO, .v8i32, 8, 11, 13, 23), .(.UMULO, .v4i32, 5, 12, 11, 12),
		.(.UMULO, .v16i16, 4, 6, 8, 13), .(.UMULO, .v8i16, 2, 8, 6, 6), .(.UMULO, .v32i8, 9, 13, 17, 33), .(.UMULO, .v16i8, 6, 19, 13, 20),
		.(.USUBSAT, .v2i64, 2, 7, 6, 6), .(.USUBSAT, .v4i64, 3, 7, 6, 10), .(.USUBSAT, .v8i32, 2, 2, 2, 4), .(.USUBSAT, .v16i16, 1, 1, 1, 2),
		.(.USUBSAT, .v32i8, 1, 1, 1, 2), .(.FMAXNUM, .f32, 2, 7, 3, 5), .(.FMAXNUM, .v4f32, 2, 7, 3, 5), .(.FMAXNUM, .v8f32, 3, 7, 3, 6),
		.(.FMAXNUM, .f64, 2, 7, 3, 5), .(.FMAXNUM, .v2f64, 2, 7, 3, 5), .(.FMAXNUM, .v4f64, 3, 7, 3, 6), .(.FSQRT, .f32, 7, 15, 1, 1),
		.(.FSQRT, .v4f32, 7, 15, 1, 1), .(.FSQRT, .v8f32, 14, 21, 1, 3), .(.FSQRT, .f64, 14, 21, 1, 1), .(.FSQRT, .v2f64, 14, 21, 1, 1),
		.(.FSQRT, .v4f64, 28, 35, 1, 3));
	public const X86CostEntry[111] cIntrinsicAVX1 = .(
		.(.ABS, .v4i64, 6, 8, 6, 12), .(.ABS, .v8i32, 3, 6, 4, 5), .(.ABS, .v16i16, 3, 6, 4, 5), .(.ABS, .v32i8, 3, 6, 4, 5),
		.(.BITREVERSE, .v4i64, 17, 20, 20, 33), .(.BITREVERSE, .v2i64, 8, 13, 10, 16), .(.BITREVERSE, .v8i32, 17, 20, 20, 33),
		.(.BITREVERSE, .v4i32, 8, 13, 10, 16), .(.BITREVERSE, .v16i16, 17, 20, 20, 33), .(.BITREVERSE, .v8i16, 8, 13, 10, 16),
		.(.BITREVERSE, .v32i8, 13, 15, 17, 26), .(.BITREVERSE, .v16i8, 7, 7, 9, 13), .(.BSWAP, .v4i64, 5, 6, 5, 10), .(.BSWAP, .v2i64, 2, 2, 1, 3),
		.(.BSWAP, .v8i32, 5, 6, 5, 10), .(.BSWAP, .v4i32, 2, 2, 1, 3), .(.BSWAP, .v16i16, 5, 6, 5, 10), .(.BSWAP, .v8i16, 2, 2, 1, 3),
		.(.CTLZ, .v4i64, 29, 33, 49, 58), .(.CTLZ, .v2i64, 14, 24, 24, 28), .(.CTLZ, .v8i32, 24, 28, 39, 48), .(.CTLZ, .v4i32, 12, 20, 19, 23),
		.(.CTLZ, .v16i16, 19, 22, 29, 38), .(.CTLZ, .v8i16, 9, 16, 14, 18), .(.CTLZ, .v32i8, 14, 15, 19, 28), .(.CTLZ, .v16i8, 7, 12, 9, 13),
		.(.CTPOP, .v4i64, 14, 18, 19, 28), .(.CTPOP, .v2i64, 7, 14, 10, 14), .(.CTPOP, .v8i32, 18, 24, 27, 36), .(.CTPOP, .v4i32, 9, 20, 14, 18),
		.(.CTPOP, .v16i16, 16, 21, 22, 31), .(.CTPOP, .v8i16, 8, 18, 11, 15), .(.CTPOP, .v32i8, 13, 15, 16, 25), .(.CTPOP, .v16i8, 6, 12, 8, 12),
		.(.CTTZ, .v4i64, 17, 22, 24, 33), .(.CTTZ, .v2i64, 9, 19, 13, 17), .(.CTTZ, .v8i32, 21, 27, 32, 41), .(.CTTZ, .v4i32, 11, 24, 17, 21),
		.(.CTTZ, .v16i16, 18, 24, 27, 36), .(.CTTZ, .v8i16, 9, 21, 14, 18), .(.CTTZ, .v32i8, 15, 18, 21, 30), .(.CTTZ, .v16i8, 8, 16, 11, 15),
		.(.SADDSAT, .v2i64, 6, 13, 8, 11), .(.SADDSAT, .v4i64, 13, 20, 15, 25), .(.SADDSAT, .v8i32, 12, 18, 14, 24), .(.SADDSAT, .v16i16, 3, 3, 5, 6),
		.(.SADDSAT, .v32i8, 3, 3, 5, 6), .(.SMAX, .v4i64, 6, 9, 6, 12), .(.SMAX, .v2i64, 3, 7, 2, 4), .(.SMAX, .v8i32, 4, 6, 5, 6),
		.(.SMAX, .v16i16, 4, 6, 5, 6), .(.SMAX, .v32i8, 4, 6, 5, 6), .(.SMIN, .v4i64, 6, 9, 6, 12), .(.SMIN, .v2i64, 3, 7, 2, 3), .(.SMIN, .v8i32, 4, 6, 5, 6),
		.(.SMIN, .v16i16, 4, 6, 5, 6), .(.SMIN, .v32i8, 4, 6, 5, 6), .(.SMULO, .v4i64, 20, 20, 33, 37), .(.SMULO, .v2i64, 9, 9, 13, 17),
		.(.SMULO, .v8i32, 15, 20, 24, 29), .(.SMULO, .v4i32, 7, 15, 11, 13), .(.SMULO, .v16i16, 8, 14, 14, 15), .(.SMULO, .v8i16, 3, 9, 6, 6),
		.(.SMULO, .v32i8, 20, 20, 37, 39), .(.SMULO, .v16i8, 9, 22, 18, 21), .(.SSUBSAT, .v2i64, 7, 13, 9, 13), .(.SSUBSAT, .v4i64, 15, 21, 18, 29),
		.(.SSUBSAT, .v8i32, 15, 19, 18, 29), .(.SSUBSAT, .v16i16, 3, 3, 5, 6), .(.SSUBSAT, .v32i8, 3, 3, 5, 6), .(.UADDSAT, .v2i64, 3, 8, 6, 6),
		.(.UADDSAT, .v4i64, 8, 11, 14, 15), .(.UADDSAT, .v8i32, 6, 6, 10, 11), .(.UADDSAT, .v16i16, 3, 3, 5, 6), .(.UADDSAT, .v32i8, 3, 3, 5, 6),
		.(.UMAX, .v4i64, 9, 10, 11, 17), .(.UMAX, .v2i64, 4, 8, 5, 7), .(.UMAX, .v8i32, 4, 6, 5, 6), .(.UMAX, .v16i16, 4, 6, 5, 6),
		.(.UMAX, .v32i8, 4, 6, 5, 6), .(.UMIN, .v4i64, 9, 10, 11, 17), .(.UMIN, .v2i64, 4, 8, 5, 7), .(.UMIN, .v8i32, 4, 6, 5, 6),
		.(.UMIN, .v16i16, 4, 6, 5, 6), .(.UMIN, .v32i8, 4, 6, 5, 6), .(.UMULO, .v4i64, 24, 26, 39, 45), .(.UMULO, .v2i64, 10, 12, 15, 20),
		.(.UMULO, .v8i32, 14, 15, 23, 28), .(.UMULO, .v4i32, 7, 12, 11, 13), .(.UMULO, .v16i16, 7, 11, 13, 14), .(.UMULO, .v8i16, 3, 8, 6, 6),
		.(.UMULO, .v32i8, 19, 19, 35, 37), .(.UMULO, .v16i8, 9, 19, 17, 20), .(.USUBSAT, .v2i64, 3, 7, 6, 6), .(.USUBSAT, .v4i64, 8, 10, 14, 15),
		.(.USUBSAT, .v8i32, 4, 4, 7, 8), .(.USUBSAT, .v8i32, 3, 3, 5, 6), .(.USUBSAT, .v16i16, 3, 3, 5, 6), .(.USUBSAT, .v32i8, 3, 3, 5, 6),
		.(.FMAXNUM, .f32, 3, 6, 3, 5), .(.FMAXNUM, .v4f32, 3, 6, 3, 5), .(.FMAXNUM, .v8f32, 5, 7, 3, 10), .(.FMAXNUM, .f64, 3, 6, 3, 5),
		.(.FMAXNUM, .v2f64, 3, 6, 3, 5), .(.FMAXNUM, .v4f64, 5, 7, 3, 10), .(.FSQRT, .f32, 21, 21, 1, 1), .(.FSQRT, .v4f32, 21, 21, 1, 1),
		.(.FSQRT, .v8f32, 42, 42, 1, 3), .(.FSQRT, .f64, 27, 27, 1, 1), .(.FSQRT, .v2f64, 27, 27, 1, 1), .(.FSQRT, .v4f64, 54, 54, 1, 3));
	public const X86CostEntry[19] cIntrinsicGFNI = .(
		.(.BITREVERSE, .i8, 3, 3, 3, 4), .(.BITREVERSE, .i16, 3, 3, 4, 6), .(.BITREVERSE, .i32, 3, 3, 4, 5), .(.BITREVERSE, .i64, 3, 3, 4, 6),
		.(.BITREVERSE, .v16i8, 1, 6, 1, 2), .(.BITREVERSE, .v32i8, 1, 6, 1, 2), .(.BITREVERSE, .v64i8, 1, 6, 1, 2), .(.BITREVERSE, .v8i16, 1, 8, 2, 4),
		.(.BITREVERSE, .v16i16, 1, 9, 2, 4), .(.BITREVERSE, .v32i16, 1, 9, 2, 4), .(.BITREVERSE, .v4i32, 1, 8, 2, 4), .(.BITREVERSE, .v8i32, 1, 9, 2, 4),
		.(.BITREVERSE, .v16i32, 1, 9, 2, 4), .(.BITREVERSE, .v2i64, 1, 8, 2, 4), .(.BITREVERSE, .v4i64, 1, 9, 2, 4), .(.BITREVERSE, .v8i64, 1, 9, 2, 4),
		.(.VROTLI, .v16i8, 1, 6, 1, 2), .(.VROTLI, .v32i8, 1, 6, 1, 2), .(.VROTLI, .v64i8, 1, 6, 1, 2));
	public const X86CostEntry[4] cIntrinsicGLM = .(
		.(.FSQRT, .f32, 19, 20, 1, 1), .(.FSQRT, .v4f32, 37, 41, 1, 5), .(.FSQRT, .f64, 34, 35, 1, 1), .(.FSQRT, .v2f64, 67, 71, 1, 5));
	public const X86CostEntry[7] cIntrinsicSLM = .(
		.(.BSWAP, .v2i64, 5, 5, 1, 5), .(.BSWAP, .v4i32, 5, 5, 1, 5), .(.BSWAP, .v8i16, 5, 5, 1, 5), .(.FSQRT, .f32, 20, 20, 1, 1),
		.(.FSQRT, .v4f32, 40, 41, 1, 5), .(.FSQRT, .f64, 35, 35, 1, 1), .(.FSQRT, .v2f64, 70, 71, 1, 5));
	public const X86CostEntry[6] cIntrinsicSSE42 = .(
		.(.FMAXNUM, .f32, 5, 5, 7, 7), .(.FMAXNUM, .v4f32, 4, 4, 4, 5), .(.FMAXNUM, .f64, 5, 5, 7, 7), .(.FMAXNUM, .v2f64, 4, 4, 4, 5),
		.(.FSQRT, .f32, 18, 18, 1, 1), .(.FSQRT, .v4f32, 18, 18, 1, 1));
	public const X86CostEntry[29] cIntrinsicSSE41 = .(
		.(.ABS, .v2i64, 3, 4, 3, 5), .(.SADDSAT, .v2i64, 10, 14, 17, 21), .(.SADDSAT, .v4i32, 5, 11, 8, 10), .(.SSUBSAT, .v2i64, 12, 19, 25, 29),
		.(.SSUBSAT, .v4i32, 6, 14, 10, 12), .(.SMAX, .v2i64, 3, 7, 2, 3), .(.SMAX, .v4i32, 1, 1, 1, 1), .(.SMAX, .v16i8, 1, 1, 1, 1),
		.(.SMIN, .v2i64, 3, 7, 2, 3), .(.SMIN, .v4i32, 1, 1, 1, 1), .(.SMIN, .v16i8, 1, 1, 1, 1), .(.SMULO, .v2i64, 9, 11, 13, 17),
		.(.SMULO, .v4i32, 20, 24, 13, 19), .(.SMULO, .v8i16, 5, 9, 8, 8), .(.SMULO, .v16i8, 13, 22, 24, 25), .(.UADDSAT, .v2i64, 6, 13, 14, 14),
		.(.UADDSAT, .v4i32, 2, 2, 4, 4), .(.USUBSAT, .v2i64, 6, 10, 14, 14), .(.USUBSAT, .v4i32, 1, 2, 2, 2), .(.UMAX, .v2i64, 2, 11, 6, 7),
		.(.UMAX, .v4i32, 1, 1, 1, 1), .(.UMAX, .v8i16, 1, 1, 1, 1), .(.UMIN, .v2i64, 2, 11, 6, 7), .(.UMIN, .v4i32, 1, 1, 1, 1), .(.UMIN, .v8i16, 1, 1, 1, 1),
		.(.UMULO, .v2i64, 14, 20, 15, 20), .(.UMULO, .v4i32, 19, 22, 12, 18), .(.UMULO, .v8i16, 4, 9, 7, 7), .(.UMULO, .v16i8, 13, 19, 18, 20));
	public const X86CostEntry[22] cIntrinsicSSSE3 = .(
		.(.ABS, .v4i32, 1, 2, 1, 1), .(.ABS, .v8i16, 1, 2, 1, 1), .(.ABS, .v16i8, 1, 2, 1, 1), .(.BITREVERSE, .v2i64, 16, 20, 11, 21),
		.(.BITREVERSE, .v4i32, 16, 20, 11, 21), .(.BITREVERSE, .v8i16, 16, 20, 11, 21), .(.BITREVERSE, .v16i8, 11, 12, 10, 16), .(.BSWAP, .v2i64, 2, 3, 1, 5),
		.(.BSWAP, .v4i32, 2, 3, 1, 5), .(.BSWAP, .v8i16, 2, 3, 1, 5), .(.CTLZ, .v2i64, 18, 28, 28, 35), .(.CTLZ, .v4i32, 15, 20, 22, 28),
		.(.CTLZ, .v8i16, 13, 17, 16, 22), .(.CTLZ, .v16i8, 11, 15, 10, 16), .(.CTPOP, .v2i64, 13, 19, 12, 18), .(.CTPOP, .v4i32, 18, 24, 16, 22),
		.(.CTPOP, .v8i16, 13, 18, 14, 20), .(.CTPOP, .v16i8, 11, 12, 10, 16), .(.CTTZ, .v2i64, 13, 25, 15, 22), .(.CTTZ, .v4i32, 18, 26, 19, 25),
		.(.CTTZ, .v8i16, 13, 20, 17, 23), .(.CTTZ, .v16i8, 11, 16, 13, 19));
	public const X86CostEntry[67] cIntrinsicSSE2 = .(
		.(.ABS, .v2i64, 3, 6, 5, 5), .(.ABS, .v4i32, 1, 4, 4, 4), .(.ABS, .v8i16, 1, 2, 3, 3), .(.ABS, .v16i8, 1, 2, 3, 3),
		.(.BITREVERSE, .v2i64, 16, 20, 32, 32), .(.BITREVERSE, .v4i32, 16, 20, 30, 30), .(.BITREVERSE, .v8i16, 16, 20, 25, 25),
		.(.BITREVERSE, .v16i8, 11, 12, 21, 21), .(.BSWAP, .v2i64, 5, 6, 11, 11), .(.BSWAP, .v4i32, 5, 5, 9, 9), .(.BSWAP, .v8i16, 5, 5, 4, 5),
		.(.CTLZ, .v2i64, 10, 45, 36, 38), .(.CTLZ, .v4i32, 10, 45, 38, 40), .(.CTLZ, .v8i16, 9, 38, 32, 34), .(.CTLZ, .v16i8, 8, 39, 29, 32),
		.(.CTPOP, .v2i64, 12, 26, 16, 18), .(.CTPOP, .v4i32, 15, 29, 21, 23), .(.CTPOP, .v8i16, 13, 25, 18, 20), .(.CTPOP, .v16i8, 10, 21, 14, 16),
		.(.CTTZ, .v2i64, 14, 28, 19, 21), .(.CTTZ, .v4i32, 18, 31, 24, 26), .(.CTTZ, .v8i16, 16, 27, 21, 23), .(.CTTZ, .v16i8, 13, 23, 17, 19),
		.(.SADDSAT, .v2i64, 12, 14, 24, 24), .(.SADDSAT, .v4i32, 6, 11, 11, 12), .(.SADDSAT, .v8i16, 1, 2, 1, 1), .(.SADDSAT, .v16i8, 1, 2, 1, 1),
		.(.SMAX, .v2i64, 4, 8, 15, 15), .(.SMAX, .v4i32, 2, 4, 5, 5), .(.SMAX, .v8i16, 1, 1, 1, 1), .(.SMAX, .v16i8, 2, 4, 5, 5),
		.(.SMIN, .v2i64, 4, 8, 15, 15), .(.SMIN, .v4i32, 2, 4, 5, 5), .(.SMIN, .v8i16, 1, 1, 1, 1), .(.SMIN, .v16i8, 2, 4, 5, 5),
		.(.SMULO, .v2i64, 30, 33, 13, 23), .(.SMULO, .v4i32, 20, 24, 23, 23), .(.SMULO, .v8i16, 5, 10, 8, 8), .(.SMULO, .v16i8, 13, 23, 24, 25),
		.(.SSUBSAT, .v2i64, 16, 19, 31, 31), .(.SSUBSAT, .v4i32, 6, 14, 12, 13), .(.SSUBSAT, .v8i16, 1, 2, 1, 1), .(.SSUBSAT, .v16i8, 1, 2, 1, 1),
		.(.UADDSAT, .v2i64, 7, 13, 14, 14), .(.UADDSAT, .v4i32, 4, 5, 7, 7), .(.UADDSAT, .v8i16, 1, 2, 1, 1), .(.UADDSAT, .v16i8, 1, 2, 1, 1),
		.(.UMAX, .v2i64, 4, 8, 15, 15), .(.UMAX, .v4i32, 2, 5, 8, 8), .(.UMAX, .v8i16, 1, 3, 3, 3), .(.UMAX, .v16i8, 1, 1, 1, 1),
		.(.UMIN, .v2i64, 4, 8, 15, 15), .(.UMIN, .v4i32, 2, 5, 8, 8), .(.UMIN, .v8i16, 1, 3, 3, 3), .(.UMIN, .v16i8, 1, 1, 1, 1),
		.(.UMULO, .v2i64, 30, 33, 15, 29), .(.UMULO, .v4i32, 19, 22, 14, 18), .(.UMULO, .v8i16, 4, 9, 7, 7), .(.UMULO, .v16i8, 13, 19, 20, 20),
		.(.USUBSAT, .v2i64, 7, 10, 14, 14), .(.USUBSAT, .v4i32, 4, 4, 7, 7), .(.USUBSAT, .v8i16, 1, 2, 1, 1), .(.USUBSAT, .v16i8, 1, 2, 1, 1),
		.(.FMAXNUM, .f64, 5, 5, 7, 7), .(.FMAXNUM, .v2f64, 4, 6, 6, 6), .(.FSQRT, .f64, 32, 32, 1, 1), .(.FSQRT, .v2f64, 32, 32, 1, 1));
	public const X86CostEntry[4] cIntrinsicSSE1 = .(
		.(.FMAXNUM, .f32, 5, 5, 7, 7), .(.FMAXNUM, .v4f32, 4, 6, 6, 6), .(.FSQRT, .f32, 28, 30, 1, 2), .(.FSQRT, .v4f32, 56, 56, 1, 2));
	public const X86CostEntry[1] cIntrinsicBMI64 = .(
		.(.CTTZ, .i64, 1, 1, 1, 1));
	public const X86CostEntry[3] cIntrinsicBMI32 = .(
		.(.CTTZ, .i32, 1, 1, 1, 1), .(.CTTZ, .i16, 2, 1, 1, 1), .(.CTTZ, .i8, 2, 1, 1, 1));
	public const X86CostEntry[1] cIntrinsicLZCNT64 = .(
		.(.CTLZ, .i64, 1, 1, 1, 1));
	public const X86CostEntry[3] cIntrinsicLZCNT32 = .(
		.(.CTLZ, .i32, 1, 1, 1, 1), .(.CTLZ, .i16, 2, 1, 1, 1), .(.CTLZ, .i8, 2, 1, 1, 1));
	public const X86CostEntry[1] cIntrinsicPOPCNT64 = .(
		.(.CTPOP, .i64, 1, 1, 1, 1));
	public const X86CostEntry[3] cIntrinsicPOPCNT32 = .(
		.(.CTPOP, .i32, 1, 1, 1, 1), .(.CTPOP, .i16, 1, 1, 2, 2), .(.CTPOP, .i8, 1, 1, 2, 2));
	public const X86CostEntry[30] cIntrinsicX64 = .(
		.(.ABS, .i64, 1, 2, 3, 3), .(.BITREVERSE, .i64, 10, 12, 20, 22), .(.BSWAP, .i64, 1, 2, 1, 2), .(.CTLZ, .i64, 1, 2, 3, 3), .(.CTLZ, .i32, 1, 2, 3, 3),
		.(.CTLZ, .i16, 2, 2, 3, 3), .(.CTLZ, .i8, 2, 2, 4, 3), .(.CTLZ_ZERO_UNDEF, .i64, 1, 2, 2, 2), .(.CTTZ, .i64, 1, 2, 2, 2), .(.CTTZ, .i32, 1, 2, 2, 2),
		.(.CTTZ, .i16, 2, 2, 2, 2), .(.CTTZ, .i8, 2, 2, 2, 2), .(.CTTZ_ZERO_UNDEF, .i64, 1, 2, 1, 2), .(.CTPOP, .i64, 10, 6, 19, 19),
		.(.ROTL, .i64, 2, 3, 1, 3), .(.ROTR, .i64, 2, 3, 1, 3), .(.VROTLI, .i64, 1, 1, 1, 1), .(.FSHL, .i64, 4, 4, 1, 4), .(.SADDSAT, .i64, 4, 4, 7, 10),
		.(.SSUBSAT, .i64, 4, 5, 8, 11), .(.UADDSAT, .i64, 2, 3, 4, 7), .(.USUBSAT, .i64, 2, 3, 4, 7), .(.SMAX, .i64, 1, 3, 2, 3), .(.SMIN, .i64, 1, 3, 2, 3),
		.(.UMAX, .i64, 1, 3, 2, 3), .(.UMIN, .i64, 1, 3, 2, 3), .(.SADDO, .i64, 2, 2, 4, 6), .(.UADDO, .i64, 2, 2, 4, 6), .(.SMULO, .i64, 4, 4, 4, 6),
		.(.UMULO, .i64, 8, 8, 4, 7));
	public const X86CostEntry[71] cIntrinsicX86 = .(
		.(.ABS, .i32, 1, 2, 3, 3), .(.ABS, .i16, 2, 2, 3, 3), .(.ABS, .i8, 2, 4, 4, 3), .(.BITREVERSE, .i32, 9, 12, 17, 19),
		.(.BITREVERSE, .i16, 9, 12, 17, 19), .(.BITREVERSE, .i8, 7, 9, 13, 14), .(.BSWAP, .i32, 1, 1, 1, 1), .(.BSWAP, .i16, 1, 2, 1, 2),
		.(.CTLZ, .i32, 2, 2, 4, 5), .(.CTLZ, .i16, 2, 2, 4, 5), .(.CTLZ, .i8, 2, 2, 5, 6), .(.CTLZ_ZERO_UNDEF, .i32, 1, 2, 2, 2),
		.(.CTLZ_ZERO_UNDEF, .i16, 2, 2, 2, 2), .(.CTLZ_ZERO_UNDEF, .i8, 2, 2, 3, 3), .(.CTTZ, .i32, 2, 2, 3, 3), .(.CTTZ, .i16, 2, 2, 2, 3),
		.(.CTTZ, .i8, 2, 2, 2, 3), .(.CTTZ_ZERO_UNDEF, .i32, 1, 2, 1, 2), .(.CTTZ_ZERO_UNDEF, .i16, 2, 2, 1, 2), .(.CTTZ_ZERO_UNDEF, .i8, 2, 2, 1, 2),
		.(.CTPOP, .i32, 8, 7, 15, 15), .(.CTPOP, .i16, 9, 8, 17, 17), .(.CTPOP, .i8, 7, 6, 6, 6), .(.ROTL, .i32, 2, 3, 1, 3), .(.ROTL, .i16, 2, 3, 1, 3),
		.(.ROTL, .i8, 2, 3, 1, 3), .(.ROTR, .i32, 2, 3, 1, 3), .(.ROTR, .i16, 2, 3, 1, 3), .(.ROTR, .i8, 2, 3, 1, 3), .(.VROTLI, .i32, 1, 1, 1, 1),
		.(.VROTLI, .i16, 1, 1, 1, 1), .(.VROTLI, .i8, 1, 1, 1, 1), .(.FSHL, .i32, 4, 4, 1, 4), .(.FSHL, .i16, 4, 4, 2, 5), .(.FSHL, .i8, 4, 4, 2, 5),
		.(.SADDSAT, .i32, 3, 4, 6, 9), .(.SADDSAT, .i16, 4, 4, 7, 10), .(.SADDSAT, .i8, 4, 5, 8, 11), .(.SSUBSAT, .i32, 4, 4, 7, 10),
		.(.SSUBSAT, .i16, 4, 4, 7, 10), .(.SSUBSAT, .i8, 4, 5, 8, 11), .(.UADDSAT, .i32, 2, 3, 4, 7), .(.UADDSAT, .i16, 2, 3, 4, 7),
		.(.UADDSAT, .i8, 3, 3, 5, 8), .(.USUBSAT, .i32, 2, 3, 4, 7), .(.USUBSAT, .i16, 2, 3, 4, 7), .(.USUBSAT, .i8, 3, 3, 5, 8), .(.SMAX, .i32, 1, 2, 2, 3),
		.(.SMAX, .i16, 1, 4, 2, 4), .(.SMAX, .i8, 1, 4, 2, 4), .(.SMIN, .i32, 1, 2, 2, 3), .(.SMIN, .i16, 1, 4, 2, 4), .(.SMIN, .i8, 1, 4, 2, 4),
		.(.UMAX, .i32, 1, 2, 2, 3), .(.UMAX, .i16, 1, 4, 2, 4), .(.UMAX, .i8, 1, 4, 2, 4), .(.UMIN, .i32, 1, 2, 2, 3), .(.UMIN, .i16, 1, 4, 2, 4),
		.(.UMIN, .i8, 1, 4, 2, 4), .(.SADDO, .i32, 2, 2, 4, 6), .(.SADDO, .i16, 2, 2, 4, 6), .(.SADDO, .i8, 2, 2, 4, 6), .(.UADDO, .i32, 2, 2, 4, 6),
		.(.UADDO, .i16, 2, 2, 4, 6), .(.UADDO, .i8, 2, 2, 4, 6), .(.SMULO, .i32, 2, 2, 4, 6), .(.SMULO, .i16, 5, 5, 4, 6), .(.SMULO, .i8, 6, 6, 4, 6),
		.(.UMULO, .i32, 6, 6, 4, 8), .(.UMULO, .i16, 6, 6, 4, 9), .(.UMULO, .i8, 6, 6, 4, 6));
}
