; Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
; under the Apache License v2.0 with LLVM Exceptions.
; See LICENSE for license information.
; SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
; Old intrinsics of X86 that upstream has no test for.

define <16 x i8> @f0(<16 x i8> %a0, <16 x i8> %a1) {
  %r = call <16 x i8> @llvm.x86.sse2.pcmpgt.b(<16 x i8> %a0, <16 x i8> %a1)
  ret <16 x i8> %r
}

define <8 x i16> @f1(<8 x i16> %a0, <8 x i16> %a1) {
  %r = call <8 x i16> @llvm.x86.sse2.pcmpgt.w(<8 x i16> %a0, <8 x i16> %a1)
  ret <8 x i16> %r
}

define <32 x i8> @f2(<32 x i8> %a0, <32 x i8> %a1) {
  %r = call <32 x i8> @llvm.x86.avx2.pcmpeq.b(<32 x i8> %a0, <32 x i8> %a1)
  ret <32 x i8> %r
}

define <8 x i32> @f3(<8 x i32> %a0, <8 x i32> %a1) {
  %r = call <8 x i32> @llvm.x86.avx2.pcmpgt.d(<8 x i32> %a0, <8 x i32> %a1)
  ret <8 x i32> %r
}

define void @f4(ptr %a0, <4 x float> %a1, i8 %a2) {
  call void @llvm.x86.avx512.mask.store.ss(ptr %a0, <4 x float> %a1, i8 %a2)
  ret void
}

define void @f5(ptr %a0, <16 x i8> %a1, i16 %a2) {
  call void @llvm.x86.avx512.mask.store.b.128(ptr %a0, <16 x i8> %a1, i16 %a2)
  ret void
}

define void @f6(ptr %a0, <32 x i16> %a1, i32 %a2) {
  call void @llvm.x86.avx512.mask.store.w.512(ptr %a0, <32 x i16> %a1, i32 %a2)
  ret void
}

define ptr @f7(ptr %a0, ptr %a1) {
  %r = call ptr @llvm.x86.seh.recoverfp(ptr %a0, ptr %a1)
  ret ptr %r
}

define i64 @f8(ptr %a0) {
  %r = call i64 @llvm.x86.rdtscp(ptr %a0)
  ret i64 %r
}

define <2 x double> @f9(<4 x float> %a0) {
  %r = call <2 x double> @llvm.x86.sse2.cvtps2pd(<4 x float> %a0)
  ret <2 x double> %r
}

declare <16 x i8> @llvm.x86.sse2.pcmpgt.b(<16 x i8>, <16 x i8>)
declare <8 x i16> @llvm.x86.sse2.pcmpgt.w(<8 x i16>, <8 x i16>)
declare <8 x i32> @llvm.x86.avx2.pcmpgt.d(<8 x i32>, <8 x i32>)
declare void @llvm.x86.avx512.mask.store.ss(ptr, <4 x float>, i8)
declare void @llvm.x86.avx512.mask.store.w.512(ptr, <32 x i16>, i32)
declare ptr @llvm.x86.seh.recoverfp(ptr, ptr)
declare <2 x double> @llvm.x86.sse2.cvtps2pd(<4 x float>)
