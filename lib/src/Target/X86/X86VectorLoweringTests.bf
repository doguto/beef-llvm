// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Tests of the port of the vector lowering in llvm/lib/Target/X86/X86ISelLowering.cpp
using System;

namespace BeefLLVM.Target;

/// Lowers vector operations. The expected instructions are those of upstream's llc -stop-after=finalize-isel for the same function.
static class X86VectorLoweringTests
{
	/// A shuffle of two vectors that come in registers. Elements of the mask without a number are undefined.
	static void Shuffle(StringView features, StringView type, StringView mask, StringView expected)
	{
		let elements = scope String();
		for (let element in mask.Split(' '))
			elements.AppendF("{}i32 {}", elements.IsEmpty ? "" : ", ", (element == "u") ? "undef" : element);
		let count = type.Substring(1, type.IndexOf(' ') - 1);
		Function(features, type, scope $"{type} %a, {type} %b", scope $"%r = shufflevector {type} %a, {type} %b, <{count} x i32> <{elements}>", expected);
	}

	static void Function(StringView features, StringView type, StringView parameters, StringView body, StringView expected)
	{
		X86SelectDAGTests.Check(scope $"""
			define {type} @f({parameters}) "target-features"="{features}" {{
			  {body}
			  ret {type} %r
			}}
			""", expected);
	}

	[Test]
	static void TestShufflesSSE2()
	{
		Shuffle("+sse2", "<4 x i32>", "0 6 2 5", "COPY COPY PSHUFDri PSHUFDri PUNPCKLDQrr COPY RET");
		Shuffle("+sse2", "<2 x double>", "1 3", "COPY COPY UNPCKHPDrr COPY RET");
		Shuffle("+sse2", "<4 x float>", "2 1 u 3", "COPY SHUFPSrri COPY RET");
		Shuffle("+sse2", "<2 x double>", "1 0", "COPY SHUFPDrri COPY RET");
		Shuffle("+sse2", "<2 x i64>", "0 0", "COPY PSHUFDri COPY RET");
		Shuffle("+sse2", "<4 x float>", "2 6 3 7", "COPY COPY UNPCKHPSrr COPY RET");
		Shuffle("+sse2", "<2 x double>", "u u", "IMPLICIT_DEF COPY RET");
		Shuffle("+sse2", "<2 x i64>", "0 3", "COPY COPY MOVSDrr COPY RET");
		Shuffle("+sse2", "<16 x i8>", "24 24 27 27 24 24 26 26 15 15 10 10 14 14 9 9", "COPY COPY PUNPCKHBWrr PSHUFLWri PUNPCKHBWrr PSHUFLWri PSHUFDri PSHUFHWri MOVSDrr COPY RET");
		Shuffle("+sse2", "<2 x i64>", "2 0", "COPY COPY PUNPCKLQDQrr COPY RET");
		Shuffle("+sse2", "<16 x i8>", "18 19 20 21 22 23 24 25 10 11 12 13 30 31 16 17", "COPY COPY MOVAPSrm PANDNrr PANDrr PORrr PSRLDQri PSLLDQri PORrr COPY RET");
		Shuffle("+sse2", "<16 x i8>", "15 14 13 12 11 10 9 8 7 6 5 4 3 2 1 0", "COPY V_SET0 PUNPCKLBWrr PSHUFDri PSHUFLWri PSHUFHWri PUNPCKHBWrr PSHUFDri PSHUFLWri PSHUFHWri PACKUSWBrr COPY RET");
		Shuffle("+sse2", "<8 x i16>", "4 6 8 10 12 14 u 10", "COPY COPY PSHUFHWri PSHUFDri PSHUFHWri PSHUFDri PSHUFLWri PSHUFHWri MOVSSrr COPY RET");
		Shuffle("+sse2", "<2 x i64>", "0 u", "COPY COPY RET");
	}

	[Test]
	static void TestOthersSSE2()
	{
		Function("+sse2", "<2 x double>", "<2 x double> %a, double %b", "%r = insertelement <2 x double> %a, double %b, i64 0",
			"COPY COPY COPY MOVSDrr COPY RET");
		Function("+sse2", "<8 x i16>", "<8 x i16> %a, i16 %b", "%r = insertelement <8 x i16> %a, i16 %b, i64 1",
			"COPY COPY PINSRWrri COPY RET");
		Function("+sse2", "<4 x i32>", "i32 %b", "%s = insertelement <4 x i32> poison, i32 %b, i64 0\n  %r = shufflevector <4 x i32> %s, <4 x i32> poison, <4 x i32> zeroinitializer",
			"COPY MOVDI2PDIrr PSHUFDri COPY RET");
		Function("+sse2", "<8 x i16>", "<8 x i16> %a, <8 x i16> %b", "%r = select <8 x i1> <i1 true, i1 false, i1 false, i1 false, i1 false, i1 true, i1 false, i1 false>, <8 x i16> %a, <8 x i16> %b",
			"COPY COPY MOVAPSrm PANDNrr PANDrr PORrr COPY RET");
		Function("+sse2", "float", "<4 x float> %a", "%r = extractelement <4 x float> %a, i64 3",
			"COPY SHUFPSrri COPY COPY RET");
		Function("+sse2", "<2 x double>", "<2 x double> %a, <2 x double> %b", "%r = select <2 x i1> <i1 false, i1 false>, <2 x double> %a, <2 x double> %b",
			"COPY COPY RET");
		Function("+sse2", "<2 x i64>", "i64 %b", "%s = insertelement <2 x i64> poison, i64 %b, i64 0\n  %r = shufflevector <2 x i64> %s, <2 x i64> poison, <2 x i32> zeroinitializer",
			"COPY MOV64toPQIrr PSHUFDri COPY RET");
	}

	[Test]
	static void TestShufflesSSSE3()
	{
		Shuffle("+ssse3", "<4 x i32>", "2 3 2 3", "COPY PSHUFDri COPY RET");
		Shuffle("+ssse3", "<16 x i8>", "u u 31 16 17 18 u u 29 30 u u 17 18 19 20", "COPY PSHUFBrm COPY RET");
		Shuffle("+ssse3", "<2 x double>", "u 3", "COPY COPY RET");
		Shuffle("+ssse3", "<4 x float>", "3 4 5 6", "COPY COPY SHUFPSrri SHUFPSrri COPY RET");
		Shuffle("+ssse3", "<8 x i16>", "1 0 3 2 u 4 7 6", "COPY PSHUFLWri PSHUFHWri COPY RET");
		Shuffle("+ssse3", "<8 x i16>", "0 u 0 0 0 0 0 0", "COPY PSHUFLWri PSHUFDri COPY RET");
		Shuffle("+ssse3", "<16 x i8>", "2 u 0 u 10 11 0 u 6 7 14 u 28 29 4 u", "COPY COPY PSHUFBrm PSHUFBrm PORrr COPY RET");
		Shuffle("+ssse3", "<4 x i32>", "2 6 3 7", "COPY COPY PUNPCKHDQrr COPY RET");
		Shuffle("+ssse3", "<16 x i8>", "u 20 5 21 6 22 7 u 12 28 13 29 14 30 15 31", "COPY COPY PSHUFDri PSHUFDri PUNPCKHBWrr COPY RET");
		Shuffle("+ssse3", "<8 x i16>", "0 9 2 3 4 13 6 15", "COPY COPY MOVAPSrm PANDNrr PANDrr PORrr COPY RET");
		Shuffle("+ssse3", "<2 x double>", "0 0", "COPY MOVDDUPrr COPY RET");
		Shuffle("+ssse3", "<4 x i32>", "6 2 4 0", "COPY COPY PSHUFDri PSHUFDri PUNPCKLDQrr COPY RET");
		Shuffle("+ssse3", "<2 x double>", "1 0", "COPY SHUFPDrri COPY RET");
		Shuffle("+ssse3", "<16 x i8>", "u 9 8 u 6 5 4 3 2 1 0 31 u 29 28 27", "COPY COPY PALIGNRrri PSHUFBrm COPY RET");
	}

	[Test]
	static void TestOthersSSSE3()
	{
		Function("+ssse3", "<2 x double>", "<2 x double> %a, <2 x double> %b", "%r = select <2 x i1> <i1 true, i1 false>, <2 x double> %a, <2 x double> %b",
			"COPY COPY MOVSDrr COPY RET");
		Function("+ssse3", "<4 x i32>", "<4 x i32> %a", "%r = ashr <4 x i32> %a, <i32 21, i32 17, i32 13, i32 21>",
			"COPY PSRADri PSRADri PUNPCKHQDQrr PSRADri PUNPCKLQDQrr SHUFPSrri COPY RET");
		Function("+ssse3", "i32", "<4 x i32> %a", "%r = extractelement <4 x i32> %a, i64 2",
			"COPY PSHUFDri MOVPDI2DIrr COPY RET");
		Function("+ssse3", "<8 x i16>", "<8 x i16> %a", "%r = shl <8 x i16> %a, <i16 6, i16 6, i16 6, i16 6, i16 6, i16 6, i16 6, i16 6>",
			"COPY PSLLWri COPY RET");
		Function("+ssse3", "<4 x float>", "", "%r = freeze <4 x float> <float 0.0, float 1.0, float 3.0, float 0.0>",
			"MOVAPSrm COPY RET");
		Function("+ssse3", "<2 x i64>", "i64 %b", "%s = insertelement <2 x i64> poison, i64 %b, i64 0\n  %r = shufflevector <2 x i64> %s, <2 x i64> poison, <2 x i32> zeroinitializer",
			"COPY MOV64toPQIrr PSHUFDri COPY RET");
		Function("+ssse3", "<4 x float>", "<4 x float> %a, <4 x float> %b", "%r = select <4 x i1> <i1 false, i1 false, i1 false, i1 true>, <4 x float> %a, <4 x float> %b",
			"COPY COPY SHUFPSrri SHUFPSrri COPY RET");
	}

	[Test]
	static void TestShufflesSSE41()
	{
		Shuffle("+sse4.1", "<4 x i32>", "3 2 1 0", "COPY PSHUFDri COPY RET");
		Shuffle("+sse4.1", "<2 x double>", "0 u", "COPY COPY RET");
		Shuffle("+sse4.1", "<4 x i32>", "u 4 4 0", "COPY COPY PUNPCKLDQrr PSHUFDri COPY RET");
		Shuffle("+sse4.1", "<16 x i8>", "10 11 10 11 10 11 10 11 10 11 10 11 10 11 10 11", "COPY PSHUFHWri PSHUFDri COPY RET");
		Shuffle("+sse4.1", "<2 x double>", "u 0", "COPY MOVDDUPrr COPY RET");
		Shuffle("+sse4.1", "<8 x i16>", "0 1 u 3 12 13 14 u", "COPY COPY PBLENDWrri COPY RET");
		Shuffle("+sse4.1", "<4 x float>", "4 6 5 6", "COPY SHUFPSrri COPY RET");
		Shuffle("+sse4.1", "<16 x i8>", "0 17 18 19 u 21 6 23 8 9 26 27 12 29 14 15", "COPY COPY MOVAPSrm COPY PBLENDVBrr0 COPY RET");
		Shuffle("+sse4.1", "<16 x i8>", "19 9 20 17 31 1 8 22 0 28 16 7 28 10 2 8", "COPY COPY PSHUFBrm PSHUFBrm PORrr COPY RET");
		Shuffle("+sse4.1", "<16 x i8>", "4 5 7 7 11 3 14 12 15 9 5 11 0 11 6 4", "COPY PSHUFBrm COPY RET");
		Shuffle("+sse4.1", "<16 x i8>", "6 7 8 9 10 11 12 13 14 15 0 1 2 3 4 5", "COPY PALIGNRrri COPY RET");
		Shuffle("+sse4.1", "<4 x float>", "4 1 7 2", "COPY COPY BLENDPSrri SHUFPSrri COPY RET");
		Shuffle("+sse4.1", "<2 x double>", "1 0", "COPY SHUFPDrri COPY RET");
		Shuffle("+sse4.1", "<8 x i16>", "3 u 1 0 3 u 1 0", "COPY PSHUFLWri PSHUFDri COPY RET");
	}

	[Test]
	static void TestOthersSSE41()
	{
		Function("+sse4.1", "<16 x i8>", "<16 x i8> %a", "%r = ashr <16 x i8> %a, <i8 5, i8 5, i8 5, i8 5, i8 5, i8 5, i8 5, i8 5, i8 5, i8 5, i8 5, i8 5, i8 5, i8 5, i8 5, i8 5>",
			"COPY PSRLWri PANDrm MOVAPSrm PXORrr PSUBBrr COPY RET");
		Function("+sse4.1", "i64", "<2 x i64> %a", "%r = extractelement <2 x i64> %a, i64 1",
			"COPY PEXTRQrri COPY RET");
		Function("+sse4.1", "<4 x i32>", "<4 x i32> %a, <4 x i32> %b", "%r = select <4 x i1> <i1 true, i1 false, i1 true, i1 false>, <4 x i32> %a, <4 x i32> %b",
			"COPY COPY PBLENDWrri COPY RET");
		Function("+sse4.1", "<2 x double>", "", "%r = freeze <2 x double> <double 3.0, double 3.0>",
			"MOVAPDrm COPY RET");
		Function("+sse4.1", "<4 x float>", "", "%r = freeze <4 x float> <float 1.0, float 1.0, float 0.0, float 3.0>",
			"MOVAPSrm COPY RET");
		Function("+sse4.1", "<2 x i64>", "<2 x i64> %a, i64 %b", "%r = insertelement <2 x i64> %a, i64 %b, i64 0",
			"COPY COPY PINSRQrri COPY RET");
		Function("+sse4.1", "<16 x i8>", "<16 x i8> %a, <16 x i8> %b", "%r = select <16 x i1> <i1 false, i1 false, i1 true, i1 true, i1 true, i1 false, i1 true, i1 true, i1 false, i1 false, i1 false, i1 true, i1 false, i1 true, i1 true, i1 false>, <16 x i8> %a, <16 x i8> %b",
			"COPY COPY MOVAPSrm COPY PBLENDVBrr0 COPY RET");
	}

	[Test]
	static void TestShufflesXOP()
	{
		Shuffle("+xop", "<8 x i16>", "0 8 2 10 0 8 2 10", "COPY COPY VPUNPCKLWDrr VPSHUFDri COPY RET");
		Shuffle("+xop", "<2 x double>", "0 0", "COPY VMOVDDUPrr COPY RET");
		Shuffle("+xop", "<4 x i32>", "0 1 1 1", "COPY VPSHUFDri COPY RET");
		Shuffle("+xop", "<4 x float>", "0 5 5 6", "COPY COPY VBLENDPSrri VPERMILPSri COPY RET");
		Shuffle("+xop", "<4 x float>", "u 1 6 7", "COPY COPY VBLENDPDrri COPY RET");
		Shuffle("+xop", "<2 x i64>", "1 3", "COPY COPY VPUNPCKHQDQrr COPY RET");
		Shuffle("+xop", "<16 x i8>", "0 0 1 1 2 2 3 3 0 0 1 1 2 2 3 3", "COPY VPUNPCKLBWrr VPSHUFDri COPY RET");
		Shuffle("+xop", "<2 x double>", "1 1", "COPY VPERMILPDri COPY RET");
		Shuffle("+xop", "<2 x double>", "2 3", "COPY COPY RET");
		Shuffle("+xop", "<2 x double>", "0 2", "COPY COPY VUNPCKLPDrr COPY RET");
		Shuffle("+xop", "<2 x i64>", "0 2", "COPY COPY VPUNPCKLQDQrr COPY RET");
		Shuffle("+xop", "<2 x i64>", "0 3", "COPY COPY VPBLENDWrri COPY RET");
		Shuffle("+xop", "<16 x i8>", "u 8 9 u 11 12 13 u u u 17 18 19 20 21 22", "COPY COPY VPALIGNRrri COPY RET");
		Shuffle("+xop", "<16 x i8>", "12 0 20 20 0 1 12 19 27 8 26 14 22 26 0 21", "COPY COPY VPPERMrrm COPY RET");
	}

	[Test]
	static void TestOthersXOP()
	{
		Function("+xop", "<16 x i8>", "<16 x i8> %a", "%r = lshr <16 x i8> %a, <i8 2, i8 1, i8 5, i8 0, i8 3, i8 4, i8 1, i8 0, i8 0, i8 4, i8 0, i8 4, i8 1, i8 3, i8 2, i8 6>",
			"COPY VPSHLBrm COPY RET");
		Function("+xop", "<8 x i16>", "<8 x i16> %a", "%r = lshr <8 x i16> %a, <i16 8, i16 7, i16 2, i16 11, i16 14, i16 12, i16 8, i16 13>",
			"COPY VPSHLWrm COPY RET");
		Function("+xop", "<2 x i64>", "<2 x i64> %a", "%r = lshr <2 x i64> %a, <i64 20, i64 20>",
			"COPY VPSRLQri COPY RET");
		Function("+xop", "<4 x float>", "<4 x float> %a, float %b", "%r = insertelement <4 x float> %a, float %b, i64 3",
			"COPY COPY COPY VINSERTPSrri COPY RET");
		Function("+xop", "i16", "<8 x i16> %a", "%r = extractelement <8 x i16> %a, i64 3",
			"COPY VPEXTRWrri COPY COPY RET");
		Function("+xop", "<2 x double>", "double %b", "%s = insertelement <2 x double> poison, double %b, i64 0\n  %r = shufflevector <2 x double> %s, <2 x double> poison, <2 x i32> zeroinitializer",
			"COPY COPY VMOVDDUPrr COPY RET");
		Function("+xop", "<8 x i16>", "<8 x i16> %a, <8 x i16> %b", "%r = select <8 x i1> <i1 false, i1 false, i1 false, i1 true, i1 true, i1 true, i1 false, i1 false>, <8 x i16> %a, <8 x i16> %b",
			"COPY COPY VPBLENDWrri COPY RET");
	}

	[Test]
	static void TestShufflesAVX()
	{
		Shuffle("+avx", "<8 x i32>", "4 12 u 13 u u 7 15", "COPY COPY VEXTRACTF128rri VEXTRACTF128rri VPUNPCKHDQrr VPUNPCKLDQrr IMPLICIT_DEF INSERT_SUBREG VINSERTF128rri COPY RET");
		Shuffle("+avx", "<4 x float>", "2 2 0 0", "COPY VPERMILPSri COPY RET");
		Shuffle("+avx", "<4 x i32>", "3 6 7 0", "COPY COPY VPSHUFDri VPSHUFDri VPBLENDWrri COPY RET");
		Shuffle("+avx", "<4 x double>", "0 4 4 0", "COPY COPY COPY VINSERTF128rri COPY VINSERTF128rri VUNPCKLPDYrr COPY RET");
		Shuffle("+avx", "<4 x i32>", "0 2 0 2", "COPY VPSHUFDri COPY RET");
		Shuffle("+avx", "<4 x i64>", "3 0 1 u", "COPY IMPLICIT_DEF VPERM2F128rri VSHUFPDYrri COPY RET");
		Shuffle("+avx", "<4 x double>", "2 3 0 1", "COPY IMPLICIT_DEF VPERM2F128rri COPY RET");
		Shuffle("+avx", "<4 x i64>", "0 0 1 1", "COPY COPY VINSERTF128rri VPERMILPDYri COPY RET");
		Shuffle("+avx", "<16 x i8>", "9 26 9 26 13 30 13 30 17 2 17 2 21 6 21 6", "COPY COPY VPSHUFBrm VPSHUFBrm VPORrr COPY RET");
		Shuffle("+avx", "<8 x i16>", "4 4 5 5 4 u u 5", "COPY VPSHUFHWri VPSHUFDri COPY RET");
		Shuffle("+avx", "<2 x double>", "3 2", "COPY VPERMILPDri COPY RET");
		Shuffle("+avx", "<2 x double>", "0 0", "COPY VMOVDDUPrr COPY RET");
		Shuffle("+avx", "<8 x i32>", "0 1 2 3 0 1 2 3", "COPY COPY VINSERTF128rri COPY RET");
		Shuffle("+avx", "<16 x i8>", "15 14 13 12 11 10 9 8 7 6 5 4 3 2 1 0", "COPY VPSHUFBrm COPY RET");
	}

	[Test]
	static void TestOthersAVX()
	{
		Function("+avx", "<4 x i64>", "<4 x i64> %a, i64 %b", "%r = insertelement <4 x i64> %a, i64 %b, i64 3",
			"COPY COPY VEXTRACTF128rri VPINSRQrri VINSERTF128rri COPY RET");
		Function("+avx", "double", "<4 x double> %a", "%r = extractelement <4 x double> %a, i64 3",
			"COPY VEXTRACTF128rri VPERMILPDri COPY COPY RET");
		Function("+avx", "<2 x double>", "<2 x double> %a, double %b", "%r = insertelement <2 x double> %a, double %b, i64 1",
			"COPY COPY COPY VUNPCKLPDrr COPY RET");
		Function("+avx", "<4 x float>", "<4 x float> %a, float %b", "%r = insertelement <4 x float> %a, float %b, i64 0",
			"COPY COPY COPY VBLENDPSrri COPY RET");
		Function("+avx", "<8 x i32>", "<8 x i32> %a", "%r = shl <8 x i32> %a, <i32 31, i32 31, i32 31, i32 31, i32 31, i32 31, i32 31, i32 31>",
			"COPY COPY VPSLLDri IMPLICIT_DEF INSERT_SUBREG VEXTRACTF128rri VPSLLDri VINSERTF128rri COPY RET");
		Function("+avx", "<8 x i32>", "<8 x i32> %a", "%r = lshr <8 x i32> %a, <i32 21, i32 21, i32 21, i32 21, i32 21, i32 21, i32 21, i32 21>",
			"COPY COPY VPSRLDri IMPLICIT_DEF INSERT_SUBREG VEXTRACTF128rri VPSRLDri VINSERTF128rri COPY RET");
		Function("+avx", "<4 x double>", "<4 x double> %a, double %b", "%r = insertelement <4 x double> %a, double %b, i64 3",
			"COPY COPY COPY VEXTRACTF128rri VUNPCKLPDrr VINSERTF128rri COPY RET");
	}

	[Test]
	static void TestShufflesAVX2()
	{
		Shuffle("+avx2", "<16 x i16>", "u 18 u 19 6 22 7 23 10 u 11 u 14 30 u 31", "COPY COPY VPSHUFLWYri VPSHUFHWYri VPSHUFLWYri VPSHUFHWYri VPBLENDWYrri COPY RET");
		Shuffle("+avx2", "<2 x i64>", "0 0", "COPY VPBROADCASTQrr COPY RET");
		Shuffle("+avx2", "<8 x i16>", "0 0 0 0 1 1 1 1", "COPY VPSHUFLWri VPSHUFDri COPY RET");
		Shuffle("+avx2", "<2 x i64>", "2 0", "COPY COPY VPUNPCKLQDQrr COPY RET");
		Shuffle("+avx2", "<16 x i8>", "0 16 13 27 2 23 21 24 22 11 4 14 23 1 16 4", "COPY COPY VPSHUFBrm VPSHUFBrm VPORrr COPY RET");
		Shuffle("+avx2", "<8 x i32>", "u 1 0 1 u 1 u u", "COPY COPY VPBROADCASTQYrr COPY RET");
		Shuffle("+avx2", "<8 x i32>", "11 2 2 3 u 11 3 12", "COPY COPY COPY VPSHUFDri IMPLICIT_DEF INSERT_SUBREG VPERMQYri VPSHUFDYri VPERMQYri VPBLENDDYrri COPY RET");
		Shuffle("+avx2", "<8 x i32>", "7 6 5 4 3 2 1 0", "COPY VPSHUFDYri VPERMQYri COPY RET");
		Shuffle("+avx2", "<4 x i32>", "u 2 1 0", "COPY VPSHUFDri COPY RET");
		Shuffle("+avx2", "<4 x double>", "4 5 u u", "COPY COPY RET");
		Shuffle("+avx2", "<4 x double>", "3 2 1 0", "COPY VPERMPDYri COPY RET");
		Shuffle("+avx2", "<4 x i32>", "4 2 0 0", "COPY COPY VPSHUFDri VPBLENDDrri COPY RET");
		Shuffle("+avx2", "<4 x float>", "u 3 2 3", "COPY VPERMILPDri COPY RET");
		Shuffle("+avx2", "<16 x i8>", "6 0 2 4 0 6 1 0 14 8 10 12 8 14 9 8", "COPY VPSHUFBrm COPY RET");
	}

	[Test]
	static void TestOthersAVX2()
	{
		Function("+avx2", "i64", "<2 x i64> %a", "%r = extractelement <2 x i64> %a, i64 0",
			"COPY VMOVPQIto64rr COPY RET");
		Function("+avx2", "<8 x float>", "", "%r = freeze <8 x float> <float 0.0, float 3.0, float 3.0, float 1.0, float 0.0, float 0.0, float 1.0, float 0.0>",
			"VMOVAPSYrm COPY RET");
		Function("+avx2", "<2 x double>", "<2 x double> %a, <2 x double> %b", "%r = select <2 x i1> <i1 false, i1 false>, <2 x double> %a, <2 x double> %b",
			"COPY COPY RET");
		Function("+avx2", "i32", "<8 x i32> %a", "%r = extractelement <8 x i32> %a, i64 0",
			"COPY COPY VMOVPDI2DIrr COPY RET");
		Function("+avx2", "<4 x i64>", "<4 x i64> %a", "%r = lshr <4 x i64> %a, <i64 17, i64 17, i64 17, i64 17>",
			"COPY VPSRLQYri COPY RET");
		Function("+avx2", "<8 x float>", "<8 x float> %a, float %b", "%r = insertelement <8 x float> %a, float %b, i64 6",
			"COPY COPY COPY VBROADCASTSSYrr VBLENDPSYrri COPY RET");
		Function("+avx2", "<16 x i8>", "", "%r = freeze <16 x i8> <i8 0, i8 3, i8 3, i8 0, i8 0, i8 0, i8 3, i8 0, i8 1, i8 3, i8 3, i8 0, i8 3, i8 3, i8 1, i8 0>",
			"VMOVDQArm COPY RET");
	}

	[Test]
	static void TestShufflesAVX512F()
	{
		Shuffle("+avx512f,+avx512vl", "<8 x i64>", "0 8 2 10 4 12 6 14", "COPY COPY VPUNPCKLQDQZrr COPY RET");
		Shuffle("+avx512f,+avx512vl", "<8 x i16>", "0 1 2 3 4 5 6 7", "COPY COPY RET");
		Shuffle("+avx512f,+avx512vl", "<2 x double>", "1 0", "COPY VPERMILPDZ128ri COPY RET");
		Shuffle("+avx512f,+avx512vl", "<16 x float>", "28 29 30 15 28 29 14 u 12 29 30 31 28 29 30 31", "COPY COPY VMOVDQA64Zrm VPERMT2PSZrr COPY RET");
		Shuffle("+avx512f,+avx512vl", "<16 x i32>", "0 2 4 6 8 10 12 14 0 2 4 6 8 10 12 14", "COPY VBROADCASTI64X4Zrm VPERMDZrr COPY RET");
		Shuffle("+avx512f,+avx512vl", "<8 x i32>", "13 14 15 12 9 10 11 8", "COPY VPSHUFDZ256ri VPERMQZ256ri COPY RET");
		Shuffle("+avx512f,+avx512vl", "<16 x i32>", "18 19 18 19 12 13 18 19 18 19 26 27 26 27 10 11", "COPY COPY VMOVDQA64Zrm VPERMT2QZrr COPY RET");
		Shuffle("+avx512f,+avx512vl", "<4 x i32>", "2 3 1 0", "COPY VPSHUFDZ128ri COPY RET");
		Shuffle("+avx512f,+avx512vl", "<8 x i64>", "2 2 2 2 3 3 3 3", "COPY VMOVDQA64Zrm VPERMQZrr COPY RET");
		Shuffle("+avx512f,+avx512vl", "<8 x i64>", "12 13 14 15 4 5 6 7", "COPY COPY VSHUFI64X2Zrri COPY RET");
		Shuffle("+avx512f,+avx512vl", "<32 x i16>", "29 30 31 0 1 2 3 4 5 6 7 8 9 u 11 12 13 14 15 16 17 18 19 20 21 u 23 24 25 26 27 28", "COPY VEXTRACTI64X4Zrri COPY VSHUFI64X2Z256rri VPALIGNRYrri VSHUFI64X2Z256rri VPALIGNRYrri IMPLICIT_DEF INSERT_SUBREG VINSERTI64X4Zrri COPY RET");
		Shuffle("+avx512f,+avx512vl", "<8 x float>", "6 7 0 1 2 3 4 5", "COPY VPERMPDZ256ri COPY RET");
		Shuffle("+avx512f,+avx512vl", "<8 x i64>", "u u u u u 7 15 2", "COPY COPY VBROADCASTI64X4Zrm VPERMT2QZrr COPY RET");
		Shuffle("+avx512f,+avx512vl", "<4 x i32>", "3 4 u 6", "COPY COPY VALIGNDZ128rri COPY RET");
	}

	[Test]
	static void TestOthersAVX512F()
	{
		Function("+avx512f,+avx512vl", "<16 x i32>", "<16 x i32> %a, <16 x i32> %b", "%r = select <16 x i1> <i1 true, i1 true, i1 true, i1 true, i1 true, i1 true, i1 false, i1 false, i1 true, i1 false, i1 false, i1 false, i1 true, i1 false, i1 true, i1 false>, <16 x i32> %a, <16 x i32> %b",
			"COPY COPY MOV16ri IMPLICIT_DEF INSERT_SUBREG COPY VMOVDQA32Zrrk COPY RET");
		Function("+avx512f,+avx512vl", "double", "<8 x double> %a", "%r = extractelement <8 x double> %a, i64 0",
			"COPY COPY COPY COPY RET");
		Function("+avx512f,+avx512vl", "double", "<2 x double> %a", "%r = extractelement <2 x double> %a, i64 1",
			"COPY VPERMILPDZ128ri COPY COPY RET");
		Function("+avx512f,+avx512vl", "<8 x float>", "<8 x float> %a, float %b", "%r = insertelement <8 x float> %a, float %b, i64 1",
			"COPY COPY COPY COPY VINSERTPSZrri IMPLICIT_DEF INSERT_SUBREG VBLENDPSYrri COPY RET");
		Function("+avx512f,+avx512vl", "<4 x double>", "", "%r = freeze <4 x double> <double 3.0, double 3.0, double 0.0, double 3.0>",
			"VMOVAPDZ256rm COPY RET");
		Function("+avx512f,+avx512vl", "<2 x i64>", "<2 x i64> %a", "%r = shl <2 x i64> %a, <i64 24, i64 24>",
			"COPY VPSLLQZ128ri COPY RET");
		Function("+avx512f,+avx512vl", "<64 x i8>", "", "%r = freeze <64 x i8> <i8 0, i8 0, i8 0, i8 0, i8 1, i8 1, i8 3, i8 0, i8 0, i8 3, i8 0, i8 0, i8 0, i8 0, i8 1, i8 0, i8 1, i8 1, i8 3, i8 3, i8 1, i8 1, i8 3, i8 0, i8 1, i8 1, i8 3, i8 0, i8 3, i8 3, i8 0, i8 1, i8 0, i8 1, i8 0, i8 1, i8 3, i8 1, i8 3, i8 0, i8 1, i8 0, i8 0, i8 3, i8 0, i8 3, i8 1, i8 3, i8 3, i8 0, i8 1, i8 3, i8 0, i8 1, i8 0, i8 3, i8 1, i8 1, i8 0, i8 0, i8 1, i8 0, i8 0, i8 3>",
			"VMOVDQA64Zrm COPY RET");
	}

	[Test]
	static void TestShufflesAVX512BW()
	{
		Shuffle("+avx512f,+avx512bw,+avx512vl", "<2 x i64>", "0 1", "COPY COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl", "<8 x double>", "1 2 3 4 5 6 7 8", "COPY COPY VMOVDQA64Zrm VPERMT2PDZrr COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl", "<8 x float>", "7 6 5 4 3 2 1 0", "COPY VPERMILPSZ256ri VPERMPDZ256ri COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl", "<4 x double>", "2 2 3 u", "COPY VPERMPDZ256ri COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl", "<4 x float>", "3 0 1 u", "COPY VPERMILPSZ128ri COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl", "<8 x i32>", "7 6 5 4 3 2 1 0", "COPY VPSHUFDZ256ri VPERMQZ256ri COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl", "<4 x float>", "u 0 0 0", "COPY VBROADCASTSSZ128rr COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl", "<8 x i64>", "7 2 u 4 4 1 3 1", "COPY VMOVDQA64Zrm VPERMQZrr COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl", "<8 x i16>", "0 8 1 9 2 10 3 11", "COPY COPY VPUNPCKLWDZ128rr COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl", "<2 x i64>", "0 0", "COPY VPBROADCASTQZ128rr COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl", "<32 x i8>", "26 25 24 31 30 u 28 u 18 u u 23 22 u 20 19 u 9 8 15 u 13 12 11 2 1 0 u 6 u u u", "COPY VPSHUFBZ256rm VPERMQZ256ri COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl", "<4 x float>", "u u u 1", "COPY VMOVDDUPZ128rr COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl", "<16 x i8>", "0 16 2 18 7 23 7 23 8 24 10 26 15 31 15 31", "COPY COPY VMOVDQA64Z128rm VPSHUFBZ128rr VPSHUFBZ128rr VPUNPCKLBWZ128rr COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl", "<4 x double>", "4 1 6 3", "COPY COPY VBLENDPDYrri COPY RET");
	}

	[Test]
	static void TestOthersAVX512BW()
	{
		Function("+avx512f,+avx512bw,+avx512vl", "i8", "<16 x i8> %a", "%r = extractelement <16 x i8> %a, i64 2",
			"COPY VPEXTRBZrri COPY COPY RET");
		Function("+avx512f,+avx512bw,+avx512vl", "<8 x i32>", "<8 x i32> %a, <8 x i32> %b", "%r = select <8 x i1> <i1 false, i1 true, i1 true, i1 true, i1 false, i1 false, i1 true, i1 true>, <8 x i32> %a, <8 x i32> %b",
			"COPY COPY VPBLENDDYrri COPY RET");
		Function("+avx512f,+avx512bw,+avx512vl", "float", "<8 x float> %a", "%r = extractelement <8 x float> %a, i64 4",
			"COPY VEXTRACTF32X4Z256rri COPY COPY RET");
		Function("+avx512f,+avx512bw,+avx512vl", "<64 x i8>", "<64 x i8> %a, i8 %b", "%r = insertelement <64 x i8> %a, i8 %b, i64 32",
			"COPY COPY VEXTRACTI32X4Zrri VPINSRBZrri VINSERTI32X4Zrri COPY RET");
		Function("+avx512f,+avx512bw,+avx512vl", "<8 x i16>", "<8 x i16> %a", "%r = lshr <8 x i16> %a, <i16 8, i16 13, i16 6, i16 1, i16 0, i16 4, i16 6, i16 13>",
			"COPY VPSRLVWZ128rm COPY RET");
		Function("+avx512f,+avx512bw,+avx512vl", "<16 x float>", "", "%r = freeze <16 x float> <float 0.0, float 1.0, float 1.0, float 0.0, float 0.0, float 1.0, float 0.0, float 0.0, float 3.0, float 1.0, float 0.0, float 3.0, float 0.0, float 3.0, float 3.0, float 0.0>",
			"VMOVAPSZrm COPY RET");
		Function("+avx512f,+avx512bw,+avx512vl", "<32 x i16>", "", "%r = freeze <32 x i16> <i16 3, i16 3, i16 3, i16 1, i16 0, i16 3, i16 0, i16 3, i16 3, i16 0, i16 1, i16 0, i16 0, i16 1, i16 0, i16 1, i16 0, i16 3, i16 0, i16 3, i16 0, i16 3, i16 1, i16 3, i16 3, i16 0, i16 1, i16 0, i16 3, i16 3, i16 1, i16 0>",
			"VMOVDQA64Zrm COPY RET");
	}

	[Test]
	static void TestShufflesAVX512VBMI()
	{
		Shuffle("+avx512f,+avx512bw,+avx512vl,+avx512vbmi", "<16 x i8>", "0 16 1 17 2 18 3 19 8 24 9 25 10 26 11 27", "COPY COPY VPSHUFDZ128ri VPSHUFDZ128ri VPUNPCKLBWZ128rr COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl,+avx512vbmi", "<32 x i16>", "20 52 20 52 21 53 21 53 22 54 22 54 23 55 23 55 28 60 28 60 29 61 29 61 30 62 30 62 31 63 31 63", "COPY COPY VMOVDQA64Zrm VPERMT2WZrr COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl,+avx512vbmi", "<16 x i32>", "0 u u 3 u 21 22 u 8 u 26 27 u u 30 u", "COPY COPY MOV8ri IMPLICIT_DEF INSERT_SUBREG COPY VMOVDQA64Zrrk COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl,+avx512vbmi", "<4 x i64>", "6 3 6 3", "COPY COPY VPBLENDDYrri VPERMQZ256ri COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl,+avx512vbmi", "<4 x float>", "4 1 u 0", "COPY COPY VSHUFPSZ128rri VSHUFPSZ128rri COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl,+avx512vbmi", "<8 x i64>", "2 9 13 14 2 3 4 14", "COPY COPY VMOVDQA64Zrm VPERMT2QZrr COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl,+avx512vbmi", "<2 x double>", "0 1", "COPY COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl,+avx512vbmi", "<4 x i32>", "4 u u 1", "COPY COPY VPUNPCKLQDQZ128rr COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl,+avx512vbmi", "<4 x i64>", "1 5 3 7", "COPY COPY VPUNPCKHQDQZ256rr COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl,+avx512vbmi", "<4 x float>", "0 0 0 0", "COPY VBROADCASTSSZ128rr COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl,+avx512vbmi", "<4 x float>", "2 1 1 2", "COPY VPERMILPSZ128ri COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl,+avx512vbmi", "<8 x float>", "0 u u 2 4 4 6 6", "COPY VMOVSLDUPZ256rr COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl,+avx512vbmi", "<4 x i32>", "6 2 6 2", "COPY COPY VPUNPCKHDQZ128rr VPBROADCASTQZ128rr COPY RET");
		Shuffle("+avx512f,+avx512bw,+avx512vl,+avx512vbmi", "<32 x i8>", "4 36 5 37 6 38 7 39 12 44 13 45 14 46 15 47 20 52 21 53 22 54 23 55 28 60 29 61 30 62 31 63", "COPY COPY VMOVDQA64Z256rm VPERMT2BZ256rr COPY RET");
	}

	[Test]
	static void TestOthersAVX512VBMI()
	{
		Function("+avx512f,+avx512bw,+avx512vl,+avx512vbmi", "i64", "<4 x i64> %a", "%r = extractelement <4 x i64> %a, i64 3",
			"COPY VEXTRACTI32X4Z256rri VPEXTRQrri COPY RET");
		Function("+avx512f,+avx512bw,+avx512vl,+avx512vbmi", "<8 x i16>", "<8 x i16> %a, i16 %b", "%r = insertelement <8 x i16> %a, i16 %b, i64 0",
			"COPY COPY VPINSRWZrri COPY RET");
		Function("+avx512f,+avx512bw,+avx512vl,+avx512vbmi", "<16 x i8>", "<16 x i8> %a", "%r = shl <16 x i8> %a, <i8 5, i8 5, i8 5, i8 5, i8 5, i8 5, i8 5, i8 5, i8 5, i8 5, i8 5, i8 5, i8 5, i8 5, i8 5, i8 5>",
			"COPY VPSLLWZ128ri VPANDQZ128rm COPY RET");
		Function("+avx512f,+avx512bw,+avx512vl,+avx512vbmi", "<2 x double>", "<2 x double> %a, double %b", "%r = insertelement <2 x double> %a, double %b, i64 1",
			"COPY COPY COPY VUNPCKLPDZ128rr COPY RET");
		Function("+avx512f,+avx512bw,+avx512vl,+avx512vbmi", "<16 x i16>", "", "%r = freeze <16 x i16> <i16 3, i16 1, i16 3, i16 1, i16 0, i16 1, i16 1, i16 3, i16 1, i16 3, i16 0, i16 1, i16 1, i16 1, i16 1, i16 0>",
			"VMOVDQA64Z256rm COPY RET");
		Function("+avx512f,+avx512bw,+avx512vl,+avx512vbmi", "<64 x i8>", "<64 x i8> %a, <64 x i8> %b", "%r = select <64 x i1> <i1 false, i1 true, i1 false, i1 true, i1 false, i1 false, i1 false, i1 true, i1 false, i1 false, i1 true, i1 true, i1 true, i1 false, i1 true, i1 false, i1 true, i1 true, i1 true, i1 false, i1 false, i1 true, i1 true, i1 true, i1 false, i1 false, i1 true, i1 true, i1 true, i1 false, i1 false, i1 false, i1 true, i1 false, i1 false, i1 true, i1 false, i1 true, i1 true, i1 true, i1 true, i1 true, i1 true, i1 true, i1 true, i1 true, i1 true, i1 true, i1 false, i1 false, i1 true, i1 false, i1 true, i1 false, i1 true, i1 false, i1 false, i1 true, i1 false, i1 true, i1 false, i1 true, i1 false, i1 true>, <64 x i8> %a, <64 x i8> %b",
			"COPY COPY MOV64ri COPY VMOVDQU8Zrrk COPY RET");
		Function("+avx512f,+avx512bw,+avx512vl,+avx512vbmi", "i8", "<16 x i8> %a", "%r = extractelement <16 x i8> %a, i64 8",
			"COPY VPEXTRBZrri COPY COPY RET");
	}

	/// Random graphs have to compute the same after the lowering. blfuzz x86lowering does the same for more of them.
	[Test]
	static void TestRandomGraphs()
	{
		let report = scope String();
		if (X86LoweringFuzz.RunAll(1, 12, report) != 0)
			Test.FatalError(report);
	}
}
