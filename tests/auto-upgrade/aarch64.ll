; Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
; under the Apache License v2.0 with LLVM Exceptions.
; See LICENSE for license information.
; SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
; Old intrinsics of AArch64.

define i64 @f0(i64 %a0) {
  %r = call i64 @llvm.aarch64.rbit.i64(i64 %a0)
  ret i64 %r
}

define ptr @f1() {
  %r = call ptr @llvm.aarch64.thread.pointer()
  ret ptr %r
}

define <2 x float> @f2(<2 x float> %a0, <8 x i8> %a1, <8 x i8> %a2) {
  %r = call <2 x float> @llvm.aarch64.neon.bfdot.v2f32.v8i8(<2 x float> %a0, <8 x i8> %a1, <8 x i8> %a2)
  ret <2 x float> %r
}

define <4 x float> @f3(<4 x float> %a0, <16 x i8> %a1, <16 x i8> %a2) {
  %r = call <4 x float> @llvm.aarch64.neon.bfdot.v4f32.v16i8(<4 x float> %a0, <16 x i8> %a1, <16 x i8> %a2)
  ret <4 x float> %r
}

define <4 x float> @f4(<4 x float> %a0, <16 x i8> %a1, <16 x i8> %a2) {
  %r = call <4 x float> @llvm.aarch64.neon.bfmmla.v4f32.v16i8(<4 x float> %a0, <16 x i8> %a1, <16 x i8> %a2)
  ret <4 x float> %r
}

define <4 x float> @f5(<4 x float> %a0, <16 x i8> %a1, <16 x i8> %a2) {
  %r = call <4 x float> @llvm.aarch64.neon.bfmlalb.v4f32.v16i8(<4 x float> %a0, <16 x i8> %a1, <16 x i8> %a2)
  ret <4 x float> %r
}

define <4 x float> @f6(<4 x float> %a0, <16 x i8> %a1, <16 x i8> %a2) {
  %r = call <4 x float> @llvm.aarch64.neon.bfmlalt.v4f32.v16i8(<4 x float> %a0, <16 x i8> %a1, <16 x i8> %a2)
  ret <4 x float> %r
}

define <2 x float> @f7(<2 x float> %a0) {
  %r = call <2 x float> @llvm.aarch64.neon.frintn.v2f32(<2 x float> %a0)
  ret <2 x float> %r
}

define <8 x i8> @f8(<8 x i8> %a0) {
  %r = call <8 x i8> @llvm.aarch64.neon.rbit.v8i8(<8 x i8> %a0)
  ret <8 x i8> %r
}

define <4 x float> @f9(<4 x float> %a0, <4 x float> %a1) {
  %r = call <4 x float> @llvm.aarch64.neon.addp.v4f32(<4 x float> %a0, <4 x float> %a1)
  ret <4 x float> %r
}

define <4 x i32> @f10(<4 x i32> %a0, <4 x i32> %a1) {
  %r = call <4 x i32> @llvm.aarch64.neon.addp.v4i32(<4 x i32> %a0, <4 x i32> %a1)
  ret <4 x i32> %r
}

define bfloat @f11(float %a0) {
  %r = call bfloat @llvm.aarch64.neon.bfcvt(float %a0)
  ret bfloat %r
}

define <8 x bfloat> @f12(<8 x bfloat> %a0, <4 x float> %a1) {
  %r = call <8 x bfloat> @llvm.aarch64.neon.bfcvtn2(<8 x bfloat> %a0, <4 x float> %a1)
  ret <8 x bfloat> %r
}

define <vscale x 4 x float> @f13(<vscale x 4 x float> %a0, <vscale x 8 x bfloat> %a1, <vscale x 8 x bfloat> %a2) {
  %r = call <vscale x 4 x float> @llvm.aarch64.sve.bfdot.lane(<vscale x 4 x float> %a0, <vscale x 8 x bfloat> %a1, <vscale x 8 x bfloat> %a2, i64 1)
  ret <vscale x 4 x float> %r
}

define <vscale x 4 x float> @f14(<vscale x 4 x float> %a0, <vscale x 8 x bfloat> %a1, <vscale x 8 x bfloat> %a2) {
  %r = call <vscale x 4 x float> @llvm.aarch64.sve.bfmlalb.lane(<vscale x 4 x float> %a0, <vscale x 8 x bfloat> %a1, <vscale x 8 x bfloat> %a2, i64 1)
  ret <vscale x 4 x float> %r
}

define <vscale x 4 x float> @f15(<vscale x 4 x float> %a0, <vscale x 8 x bfloat> %a1, <vscale x 8 x bfloat> %a2) {
  %r = call <vscale x 4 x float> @llvm.aarch64.sve.bfmlalt.lane(<vscale x 4 x float> %a0, <vscale x 8 x bfloat> %a1, <vscale x 8 x bfloat> %a2, i64 1)
  ret <vscale x 4 x float> %r
}

define <vscale x 8 x bfloat> @f16(<vscale x 8 x bfloat> %a0, <vscale x 8 x i1> %a1, <vscale x 4 x float> %a2) {
  %r = call <vscale x 8 x bfloat> @llvm.aarch64.sve.fcvt.bf16f32(<vscale x 8 x bfloat> %a0, <vscale x 8 x i1> %a1, <vscale x 4 x float> %a2)
  ret <vscale x 8 x bfloat> %r
}

define <vscale x 8 x bfloat> @f17(<vscale x 8 x bfloat> %a0, <vscale x 8 x i1> %a1, <vscale x 4 x float> %a2) {
  %r = call <vscale x 8 x bfloat> @llvm.aarch64.sve.fcvtnt.bf16f32(<vscale x 8 x bfloat> %a0, <vscale x 8 x i1> %a1, <vscale x 4 x float> %a2)
  ret <vscale x 8 x bfloat> %r
}

define <4 x float> @f18(<vscale x 4 x i1> %a0, <vscale x 4 x float> %a1) {
  %r = call <4 x float> @llvm.aarch64.sve.addqv.v4f32.nxv4f32(<vscale x 4 x i1> %a0, <vscale x 4 x float> %a1)
  ret <4 x float> %r
}

define <4 x i32> @f19(<vscale x 4 x i1> %a0, <vscale x 4 x i32> %a1) {
  %r = call <4 x i32> @llvm.aarch64.sve.addqv.v4i32.nxv4i32(<vscale x 4 x i1> %a0, <vscale x 4 x i32> %a1)
  ret <4 x i32> %r
}

define <vscale x 8 x i32> @f20(<vscale x 4 x i1> %a0, ptr %a1) {
  %r = call <vscale x 8 x i32> @llvm.aarch64.sve.ld2.nxv8i32.nxv4i1(<vscale x 4 x i1> %a0, ptr %a1)
  ret <vscale x 8 x i32> %r
}

define <vscale x 8 x i32> @f21(<vscale x 4 x i32> %a0, <vscale x 4 x i32> %a1) {
  %r = call <vscale x 8 x i32> @llvm.aarch64.sve.tuple.create2.nxv8i32.nxv4i32(<vscale x 4 x i32> %a0, <vscale x 4 x i32> %a1)
  ret <vscale x 8 x i32> %r
}

define <vscale x 4 x i32> @f22(<vscale x 8 x i32> %a0) {
  %r = call <vscale x 4 x i32> @llvm.aarch64.sve.tuple.get.nxv4i32.nxv8i32(<vscale x 8 x i32> %a0, i32 1)
  ret <vscale x 4 x i32> %r
}

define <vscale x 8 x i32> @f23(<vscale x 8 x i32> %a0, <vscale x 4 x i32> %a2) {
  %r = call <vscale x 8 x i32> @llvm.aarch64.sve.tuple.set.nxv8i32.nxv4i32(<vscale x 8 x i32> %a0, i32 1, <vscale x 4 x i32> %a2)
  ret <vscale x 8 x i32> %r
}

define <vscale x 12 x i32> @f24(<vscale x 4 x i1> %a0, ptr %a1) {
  %r = call <vscale x 12 x i32> @llvm.aarch64.sve.ld3.nxv12i32.nxv4i1(<vscale x 4 x i1> %a0, ptr %a1)
  ret <vscale x 12 x i32> %r
}

define <vscale x 12 x i32> @f25(<vscale x 4 x i32> %a0, <vscale x 4 x i32> %a1, <vscale x 4 x i32> %a2) {
  %r = call <vscale x 12 x i32> @llvm.aarch64.sve.tuple.create3.nxv12i32.nxv4i32(<vscale x 4 x i32> %a0, <vscale x 4 x i32> %a1, <vscale x 4 x i32> %a2)
  ret <vscale x 12 x i32> %r
}

define <vscale x 4 x i32> @f26(<vscale x 12 x i32> %a0) {
  %r = call <vscale x 4 x i32> @llvm.aarch64.sve.tuple.get.nxv4i32.nxv12i32(<vscale x 12 x i32> %a0, i32 1)
  ret <vscale x 4 x i32> %r
}

define <vscale x 12 x i32> @f27(<vscale x 12 x i32> %a0, <vscale x 4 x i32> %a2) {
  %r = call <vscale x 12 x i32> @llvm.aarch64.sve.tuple.set.nxv12i32.nxv4i32(<vscale x 12 x i32> %a0, i32 1, <vscale x 4 x i32> %a2)
  ret <vscale x 12 x i32> %r
}

define <vscale x 16 x i32> @f28(<vscale x 4 x i1> %a0, ptr %a1) {
  %r = call <vscale x 16 x i32> @llvm.aarch64.sve.ld4.nxv16i32.nxv4i1(<vscale x 4 x i1> %a0, ptr %a1)
  ret <vscale x 16 x i32> %r
}

define <vscale x 16 x i32> @f29(<vscale x 4 x i32> %a0, <vscale x 4 x i32> %a1, <vscale x 4 x i32> %a2, <vscale x 4 x i32> %a3) {
  %r = call <vscale x 16 x i32> @llvm.aarch64.sve.tuple.create4.nxv16i32.nxv4i32(<vscale x 4 x i32> %a0, <vscale x 4 x i32> %a1, <vscale x 4 x i32> %a2, <vscale x 4 x i32> %a3)
  ret <vscale x 16 x i32> %r
}

define <vscale x 4 x i32> @f30(<vscale x 16 x i32> %a0) {
  %r = call <vscale x 4 x i32> @llvm.aarch64.sve.tuple.get.nxv4i32.nxv16i32(<vscale x 16 x i32> %a0, i32 1)
  ret <vscale x 4 x i32> %r
}

define <vscale x 16 x i32> @f31(<vscale x 16 x i32> %a0, <vscale x 4 x i32> %a2) {
  %r = call <vscale x 16 x i32> @llvm.aarch64.sve.tuple.set.nxv16i32.nxv4i32(<vscale x 16 x i32> %a0, i32 1, <vscale x 4 x i32> %a2)
  ret <vscale x 16 x i32> %r
}

define <vscale x 4 x i32> @f32(<vscale x 4 x i32> %a0) {
  %r = call <vscale x 4 x i32> @llvm.aarch64.sve.rev.nxv4i32(<vscale x 4 x i32> %a0)
  ret <vscale x 4 x i32> %r
}

define <vscale x 2 x double> @f33(<vscale x 2 x double> %a0) {
  %r = call <vscale x 2 x double> @llvm.aarch64.sve.rev.nxv2f64(<vscale x 2 x double> %a0)
  ret <vscale x 2 x double> %r
}

declare i64 @llvm.aarch64.rbit.i64(i64)
declare ptr @llvm.aarch64.thread.pointer()
declare <4 x float> @llvm.aarch64.neon.bfdot.v4f32.v16i8(<4 x float>, <16 x i8>, <16 x i8>)
declare <4 x float> @llvm.aarch64.neon.bfmmla.v4f32.v16i8(<4 x float>, <16 x i8>, <16 x i8>)
declare <4 x float> @llvm.aarch64.neon.bfmlalt.v4f32.v16i8(<4 x float>, <16 x i8>, <16 x i8>)
declare <2 x float> @llvm.aarch64.neon.frintn.v2f32(<2 x float>)
declare <4 x float> @llvm.aarch64.neon.addp.v4f32(<4 x float>, <4 x float>)
declare <4 x i32> @llvm.aarch64.neon.addp.v4i32(<4 x i32>, <4 x i32>)
declare <8 x bfloat> @llvm.aarch64.neon.bfcvtn2(<8 x bfloat>, <4 x float>)
declare <vscale x 4 x float> @llvm.aarch64.sve.bfdot.lane(<vscale x 4 x float>, <vscale x 8 x bfloat>, <vscale x 8 x bfloat>, i64)
declare <vscale x 4 x float> @llvm.aarch64.sve.bfmlalt.lane(<vscale x 4 x float>, <vscale x 8 x bfloat>, <vscale x 8 x bfloat>, i64)
declare <vscale x 8 x bfloat> @llvm.aarch64.sve.fcvt.bf16f32(<vscale x 8 x bfloat>, <vscale x 8 x i1>, <vscale x 4 x float>)
declare <4 x float> @llvm.aarch64.sve.addqv.v4f32.nxv4f32(<vscale x 4 x i1>, <vscale x 4 x float>)
declare <4 x i32> @llvm.aarch64.sve.addqv.v4i32.nxv4i32(<vscale x 4 x i1>, <vscale x 4 x i32>)
declare <vscale x 8 x i32> @llvm.aarch64.sve.tuple.create2.nxv8i32.nxv4i32(<vscale x 4 x i32>, <vscale x 4 x i32>)
declare <vscale x 4 x i32> @llvm.aarch64.sve.tuple.get.nxv4i32.nxv8i32(<vscale x 8 x i32>, i32)
declare <vscale x 12 x i32> @llvm.aarch64.sve.ld3.nxv12i32.nxv4i1(<vscale x 4 x i1>, ptr)
declare <vscale x 12 x i32> @llvm.aarch64.sve.tuple.create3.nxv12i32.nxv4i32(<vscale x 4 x i32>, <vscale x 4 x i32>, <vscale x 4 x i32>)
declare <vscale x 12 x i32> @llvm.aarch64.sve.tuple.set.nxv12i32.nxv4i32(<vscale x 12 x i32>, i32, <vscale x 4 x i32>)
declare <vscale x 16 x i32> @llvm.aarch64.sve.ld4.nxv16i32.nxv4i1(<vscale x 4 x i1>, ptr)
declare <vscale x 4 x i32> @llvm.aarch64.sve.tuple.get.nxv4i32.nxv16i32(<vscale x 16 x i32>, i32)
declare <vscale x 16 x i32> @llvm.aarch64.sve.tuple.set.nxv16i32.nxv4i32(<vscale x 16 x i32>, i32, <vscale x 4 x i32>)
declare <vscale x 2 x double> @llvm.aarch64.sve.rev.nxv2f64(<vscale x 2 x double>)
