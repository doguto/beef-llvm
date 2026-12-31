; Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
; under the Apache License v2.0 with LLVM Exceptions.
; See LICENSE for license information.
; SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
; Old intrinsics of WebAssembly.

define <4 x float> @f0(<4 x float> %a0, <4 x float> %a1, <4 x float> %a2) {
  %r = call <4 x float> @llvm.wasm.fma.v4f32(<4 x float> %a0, <4 x float> %a1, <4 x float> %a2)
  ret <4 x float> %r
}

define <4 x float> @f1(<4 x float> %a0, <4 x float> %a1, <4 x float> %a2) {
  %r = call <4 x float> @llvm.wasm.fms.v4f32(<4 x float> %a0, <4 x float> %a1, <4 x float> %a2)
  ret <4 x float> %r
}

define <16 x i8> @f2(<16 x i8> %a0, <16 x i8> %a1, <16 x i8> %a2) {
  %r = call <16 x i8> @llvm.wasm.laneselect.v16i8(<16 x i8> %a0, <16 x i8> %a1, <16 x i8> %a2)
  ret <16 x i8> %r
}

define <8 x i16> @f3(<16 x i8> %a0, <16 x i8> %a1) {
  %r = call <8 x i16> @llvm.wasm.dot.i8x16.i7x16.signed(<16 x i8> %a0, <16 x i8> %a1)
  ret <8 x i16> %r
}

define <4 x i32> @f4(<16 x i8> %a0, <16 x i8> %a1, <4 x i32> %a2) {
  %r = call <4 x i32> @llvm.wasm.dot.i8x16.i7x16.add.signed(<16 x i8> %a0, <16 x i8> %a1, <4 x i32> %a2)
  ret <4 x i32> %r
}

declare <4 x float> @llvm.wasm.fma.v4f32(<4 x float>, <4 x float>, <4 x float>)
declare <4 x float> @llvm.wasm.fms.v4f32(<4 x float>, <4 x float>, <4 x float>)
declare <8 x i16> @llvm.wasm.dot.i8x16.i7x16.signed(<16 x i8>, <16 x i8>)
declare <4 x i32> @llvm.wasm.dot.i8x16.i7x16.add.signed(<16 x i8>, <16 x i8>, <4 x i32>)
