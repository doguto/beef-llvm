; Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
; under the Apache License v2.0 with LLVM Exceptions.
; See LICENSE for license information.
; SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
; Old intrinsics of ARM.

define i32 @f0(i32 %a0) {
  %r = call i32 @llvm.arm.rbit(i32 %a0)
  ret i32 %r
}

define ptr @f1() {
  %r = call ptr @llvm.arm.thread.pointer()
  ret ptr %r
}

define <2 x float> @f2(<2 x float> %a0, <8 x i8> %a1, <8 x i8> %a2) {
  %r = call <2 x float> @llvm.arm.neon.bfdot.v2f32.v8i8(<2 x float> %a0, <8 x i8> %a1, <8 x i8> %a2)
  ret <2 x float> %r
}

define <4 x float> @f3(<4 x float> %a0, <16 x i8> %a1, <16 x i8> %a2) {
  %r = call <4 x float> @llvm.arm.neon.bfdot.v4f32.v16i8(<4 x float> %a0, <16 x i8> %a1, <16 x i8> %a2)
  ret <4 x float> %r
}

define <4 x float> @f4(<4 x float> %a0, <16 x i8> %a1, <16 x i8> %a2) {
  %r = call <4 x float> @llvm.arm.neon.bfmmla.v4f32.v16i8(<4 x float> %a0, <16 x i8> %a1, <16 x i8> %a2)
  ret <4 x float> %r
}

define <4 x float> @f5(<4 x float> %a0, <16 x i8> %a1, <16 x i8> %a2) {
  %r = call <4 x float> @llvm.arm.neon.bfmlalb.v4f32.v16i8(<4 x float> %a0, <16 x i8> %a1, <16 x i8> %a2)
  ret <4 x float> %r
}

define <4 x float> @f6(<4 x float> %a0, <16 x i8> %a1, <16 x i8> %a2) {
  %r = call <4 x float> @llvm.arm.neon.bfmlalt.v4f32.v16i8(<4 x float> %a0, <16 x i8> %a1, <16 x i8> %a2)
  ret <4 x float> %r
}

define <8 x i8> @f7(<8 x i8> %a0) {
  %r = call <8 x i8> @llvm.arm.neon.vclz.v8i8(<8 x i8> %a0, i1 false)
  ret <8 x i8> %r
}

define <8 x i8> @f8(<8 x i8> %a0) {
  %r = call <8 x i8> @llvm.arm.neon.vcnt.v8i8(<8 x i8> %a0)
  ret <8 x i8> %r
}

define <4 x i16> @f9(<4 x i16> %a0, <4 x i16> %a1) {
  %r = call <4 x i16> @llvm.arm.neon.vqadds.v4i16(<4 x i16> %a0, <4 x i16> %a1)
  ret <4 x i16> %r
}

define <4 x i16> @f10(<4 x i16> %a0, <4 x i16> %a1) {
  %r = call <4 x i16> @llvm.arm.neon.vqaddu.v4i16(<4 x i16> %a0, <4 x i16> %a1)
  ret <4 x i16> %r
}

define <4 x i16> @f11(<4 x i16> %a0, <4 x i16> %a1) {
  %r = call <4 x i16> @llvm.arm.neon.vqsubs.v4i16(<4 x i16> %a0, <4 x i16> %a1)
  ret <4 x i16> %r
}

define <4 x i16> @f12(<4 x i16> %a0, <4 x i16> %a1) {
  %r = call <4 x i16> @llvm.arm.neon.vqsubu.v4i16(<4 x i16> %a0, <4 x i16> %a1)
  ret <4 x i16> %r
}

define <2 x float> @f13(<2 x float> %a0) {
  %r = call <2 x float> @llvm.arm.neon.vrinta.v2f32(<2 x float> %a0)
  ret <2 x float> %r
}

define <2 x float> @f14(<2 x float> %a0) {
  %r = call <2 x float> @llvm.arm.neon.vrintn.v2f32(<2 x float> %a0)
  ret <2 x float> %r
}

define <2 x float> @f15(<2 x float> %a0) {
  %r = call <2 x float> @llvm.arm.neon.vrintm.v2f32(<2 x float> %a0)
  ret <2 x float> %r
}

define <2 x float> @f16(<2 x float> %a0) {
  %r = call <2 x float> @llvm.arm.neon.vrintp.v2f32(<2 x float> %a0)
  ret <2 x float> %r
}

define <2 x float> @f17(<2 x float> %a0) {
  %r = call <2 x float> @llvm.arm.neon.vrintx.v2f32(<2 x float> %a0)
  ret <2 x float> %r
}

define <2 x float> @f18(<2 x float> %a0) {
  %r = call <2 x float> @llvm.arm.neon.vrintz.v2f32(<2 x float> %a0)
  ret <2 x float> %r
}

define void @f19(ptr %a0, <8 x i8> %a1) {
  call void @llvm.arm.neon.vst1.v8i8(ptr %a0, <8 x i8> %a1, i32 1)
  ret void
}

define void @f20(ptr %a0, <8 x i8> %a1, <8 x i8> %a2) {
  call void @llvm.arm.neon.vst2.v8i8(ptr %a0, <8 x i8> %a1, <8 x i8> %a2, i32 1)
  ret void
}

define void @f21(ptr %a0, <8 x i8> %a1, <8 x i8> %a2, <8 x i8> %a3) {
  call void @llvm.arm.neon.vst3.v8i8(ptr %a0, <8 x i8> %a1, <8 x i8> %a2, <8 x i8> %a3, i32 1)
  ret void
}

define void @f22(ptr %a0, <8 x i8> %a1, <8 x i8> %a2, <8 x i8> %a3, <8 x i8> %a4) {
  call void @llvm.arm.neon.vst4.v8i8(ptr %a0, <8 x i8> %a1, <8 x i8> %a2, <8 x i8> %a3, <8 x i8> %a4, i32 1)
  ret void
}

define void @f23(ptr %a0, <4 x i16> %a1, <4 x i16> %a2) {
  call void @llvm.arm.neon.vst2lane.v4i16(ptr %a0, <4 x i16> %a1, <4 x i16> %a2, i32 1, i32 2)
  ret void
}

define void @f24(ptr %a0, <4 x i16> %a1, <4 x i16> %a2, <4 x i16> %a3) {
  call void @llvm.arm.neon.vst3lane.v4i16(ptr %a0, <4 x i16> %a1, <4 x i16> %a2, <4 x i16> %a3, i32 1, i32 2)
  ret void
}

define void @f25(ptr %a0, <4 x i16> %a1, <4 x i16> %a2, <4 x i16> %a3, <4 x i16> %a4) {
  call void @llvm.arm.neon.vst4lane.v4i16(ptr %a0, <4 x i16> %a1, <4 x i16> %a2, <4 x i16> %a3, <4 x i16> %a4, i32 1, i32 2)
  ret void
}

define <4 x i1> @f26(i32 %a0) {
  %r = call <4 x i1> @llvm.arm.mve.vctp64(i32 %a0)
  ret <4 x i1> %r
}

define <4 x float> @f27(<4 x float> %a0) {
  %r = call <4 x float> @llvm.arm.mve.vrintn.v4f32(<4 x float> %a0)
  ret <4 x float> %r
}

define <2 x i64> @f28(<4 x i32> %a0, <4 x i32> %a1, <4 x i1> %a4, <2 x i64> %a5) {
  %r = call <2 x i64> @llvm.arm.mve.mull.int.predicated.v2i64.v4i32.v4i1(<4 x i32> %a0, <4 x i32> %a1, i32 0, i32 1, <4 x i1> %a4, <2 x i64> %a5)
  ret <2 x i64> %r
}

define <2 x i64> @f29(<4 x i32> %a0, <4 x i32> %a1, <4 x i1> %a3, <2 x i64> %a4) {
  %r = call <2 x i64> @llvm.arm.mve.vqdmull.predicated.v2i64.v4i32.v4i1(<4 x i32> %a0, <4 x i32> %a1, i32 0, <4 x i1> %a3, <2 x i64> %a4)
  ret <2 x i64> %r
}

define <2 x i64> @f30(<2 x i64> %a0, <4 x i1> %a2) {
  %r = call <2 x i64> @llvm.arm.mve.vldr.gather.base.predicated.v2i64.v2i64.v4i1(<2 x i64> %a0, i32 16, <4 x i1> %a2)
  ret <2 x i64> %r
}

define { <2 x i64>, <2 x i64> } @f31(<2 x i64> %a0, <4 x i1> %a2) {
  %r = call { <2 x i64>, <2 x i64> } @llvm.arm.mve.vldr.gather.base.wb.predicated.v2i64.v2i64.v4i1(<2 x i64> %a0, i32 16, <4 x i1> %a2)
  ret { <2 x i64>, <2 x i64> } %r
}

define <2 x i64> @f32(ptr %a0, <2 x i64> %a1, <4 x i1> %a5) {
  %r = call <2 x i64> @llvm.arm.mve.vldr.gather.offset.predicated.v2i64.p0i64.v2i64.v4i1(ptr %a0, <2 x i64> %a1, i32 64, i32 3, i32 0, <4 x i1> %a5)
  ret <2 x i64> %r
}

define <2 x i64> @f33(ptr %a0, <2 x i64> %a1, <4 x i1> %a5) {
  %r = call <2 x i64> @llvm.arm.mve.vldr.gather.offset.predicated.v2i64.p0.v2i64.v4i1(ptr %a0, <2 x i64> %a1, i32 64, i32 0, i32 0, <4 x i1> %a5)
  ret <2 x i64> %r
}

define void @f34(<2 x i64> %a0, <2 x i64> %a2, <4 x i1> %a3) {
  call void @llvm.arm.mve.vstr.scatter.base.predicated.v2i64.v2i64.v4i1(<2 x i64> %a0, i32 16, <2 x i64> %a2, <4 x i1> %a3)
  ret void
}

define <2 x i64> @f35(<2 x i64> %a0, <2 x i64> %a2, <4 x i1> %a3) {
  %r = call <2 x i64> @llvm.arm.mve.vstr.scatter.base.wb.predicated.v2i64.v2i64.v4i1(<2 x i64> %a0, i32 16, <2 x i64> %a2, <4 x i1> %a3)
  ret <2 x i64> %r
}

define void @f36(ptr %a0, <2 x i64> %a1, <2 x i64> %a2, <4 x i1> %a5) {
  call void @llvm.arm.mve.vstr.scatter.offset.predicated.p0i64.v2i64.v2i64.v4i1(ptr %a0, <2 x i64> %a1, <2 x i64> %a2, i32 64, i32 0, <4 x i1> %a5)
  ret void
}

define void @f37(ptr %a0, <2 x i64> %a1, <2 x i64> %a2, <4 x i1> %a5) {
  call void @llvm.arm.mve.vstr.scatter.offset.predicated.p0.v2i64.v2i64.v4i1(ptr %a0, <2 x i64> %a1, <2 x i64> %a2, i32 64, i32 3, <4 x i1> %a5)
  ret void
}

define <2 x i64> @f38(<2 x i64> %a1, <4 x i1> %a3) {
  %r = call <2 x i64> @llvm.arm.cde.vcx1q.predicated.v2i64.v4i1(i32 0, <2 x i64> %a1, i32 1, <4 x i1> %a3)
  ret <2 x i64> %r
}

define <2 x i64> @f39(<2 x i64> %a1, <4 x i1> %a3) {
  %r = call <2 x i64> @llvm.arm.cde.vcx1qa.predicated.v2i64.v4i1(i32 0, <2 x i64> %a1, i32 1, <4 x i1> %a3)
  ret <2 x i64> %r
}

define <2 x i64> @f40(<2 x i64> %a1, <16 x i8> %a2, <4 x i1> %a4) {
  %r = call <2 x i64> @llvm.arm.cde.vcx2q.predicated.v2i64.v4i1(i32 0, <2 x i64> %a1, <16 x i8> %a2, i32 1, <4 x i1> %a4)
  ret <2 x i64> %r
}

define <2 x i64> @f41(<2 x i64> %a1, <16 x i8> %a2, <4 x i1> %a4) {
  %r = call <2 x i64> @llvm.arm.cde.vcx2qa.predicated.v2i64.v4i1(i32 0, <2 x i64> %a1, <16 x i8> %a2, i32 1, <4 x i1> %a4)
  ret <2 x i64> %r
}

define <2 x i64> @f42(<2 x i64> %a1, <16 x i8> %a2, <16 x i8> %a3, <4 x i1> %a5) {
  %r = call <2 x i64> @llvm.arm.cde.vcx3q.predicated.v2i64.v4i1(i32 0, <2 x i64> %a1, <16 x i8> %a2, <16 x i8> %a3, i32 1, <4 x i1> %a5)
  ret <2 x i64> %r
}

define <2 x i64> @f43(<2 x i64> %a1, <16 x i8> %a2, <16 x i8> %a3, <4 x i1> %a5) {
  %r = call <2 x i64> @llvm.arm.cde.vcx3qa.predicated.v2i64.v4i1(i32 0, <2 x i64> %a1, <16 x i8> %a2, <16 x i8> %a3, i32 1, <4 x i1> %a5)
  ret <2 x i64> %r
}

declare i32 @llvm.arm.rbit(i32)
declare ptr @llvm.arm.thread.pointer()
declare <4 x float> @llvm.arm.neon.bfdot.v4f32.v16i8(<4 x float>, <16 x i8>, <16 x i8>)
declare <4 x float> @llvm.arm.neon.bfmmla.v4f32.v16i8(<4 x float>, <16 x i8>, <16 x i8>)
declare <4 x float> @llvm.arm.neon.bfmlalt.v4f32.v16i8(<4 x float>, <16 x i8>, <16 x i8>)
declare <8 x i8> @llvm.arm.neon.vclz.v8i8(<8 x i8>, i1)
declare <4 x i16> @llvm.arm.neon.vqadds.v4i16(<4 x i16>, <4 x i16>)
declare <4 x i16> @llvm.arm.neon.vqaddu.v4i16(<4 x i16>, <4 x i16>)
declare <4 x i16> @llvm.arm.neon.vqsubu.v4i16(<4 x i16>, <4 x i16>)
declare <2 x float> @llvm.arm.neon.vrinta.v2f32(<2 x float>)
declare <2 x float> @llvm.arm.neon.vrintm.v2f32(<2 x float>)
declare <2 x float> @llvm.arm.neon.vrintp.v2f32(<2 x float>)
declare <2 x float> @llvm.arm.neon.vrintz.v2f32(<2 x float>)
declare void @llvm.arm.neon.vst1.v8i8(ptr, <8 x i8>, i32)
declare void @llvm.arm.neon.vst3.v8i8(ptr, <8 x i8>, <8 x i8>, <8 x i8>, i32)
declare void @llvm.arm.neon.vst4.v8i8(ptr, <8 x i8>, <8 x i8>, <8 x i8>, <8 x i8>, i32)
declare void @llvm.arm.neon.vst3lane.v4i16(ptr, <4 x i16>, <4 x i16>, <4 x i16>, i32, i32)
declare void @llvm.arm.neon.vst4lane.v4i16(ptr, <4 x i16>, <4 x i16>, <4 x i16>, <4 x i16>, i32, i32)
declare <4 x float> @llvm.arm.mve.vrintn.v4f32(<4 x float>)
declare <2 x i64> @llvm.arm.mve.mull.int.predicated.v2i64.v4i32.v4i1(<4 x i32>, <4 x i32>, i32, i32, <4 x i1>, <2 x i64>)
declare <2 x i64> @llvm.arm.mve.vldr.gather.base.predicated.v2i64.v2i64.v4i1(<2 x i64>, i32, <4 x i1>)
declare { <2 x i64>, <2 x i64> } @llvm.arm.mve.vldr.gather.base.wb.predicated.v2i64.v2i64.v4i1(<2 x i64>, i32, <4 x i1>)
declare <2 x i64> @llvm.arm.mve.vldr.gather.offset.predicated.v2i64.p0.v2i64.v4i1(ptr, <2 x i64>, i32, i32, i32, <4 x i1>)
declare void @llvm.arm.mve.vstr.scatter.base.predicated.v2i64.v2i64.v4i1(<2 x i64>, i32, <2 x i64>, <4 x i1>)
declare void @llvm.arm.mve.vstr.scatter.offset.predicated.p0i64.v2i64.v2i64.v4i1(ptr, <2 x i64>, <2 x i64>, i32, i32, <4 x i1>)
declare void @llvm.arm.mve.vstr.scatter.offset.predicated.p0.v2i64.v2i64.v4i1(ptr, <2 x i64>, <2 x i64>, i32, i32, <4 x i1>)
declare <2 x i64> @llvm.arm.cde.vcx1qa.predicated.v2i64.v4i1(i32, <2 x i64>, i32, <4 x i1>)
declare <2 x i64> @llvm.arm.cde.vcx2q.predicated.v2i64.v4i1(i32, <2 x i64>, <16 x i8>, i32, <4 x i1>)
declare <2 x i64> @llvm.arm.cde.vcx3q.predicated.v2i64.v4i1(i32, <2 x i64>, <16 x i8>, <16 x i8>, i32, <4 x i1>)
declare <2 x i64> @llvm.arm.cde.vcx3qa.predicated.v2i64.v4i1(i32, <2 x i64>, <16 x i8>, <16 x i8>, i32, <4 x i1>)
