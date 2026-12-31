; Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
; under the Apache License v2.0 with LLVM Exceptions.
; See LICENSE for license information.
; SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
; Old intrinsics and annotations of NVVM.

define i32 @f0(i32 %a0) {
  %r = call i32 @llvm.nvvm.brev32(i32 %a0)
  ret i32 %r
}

define i64 @f1(i64 %a0) {
  %r = call i64 @llvm.nvvm.brev64(i64 %a0)
  ret i64 %r
}

define i32 @f2(i32 %a0) {
  %r = call i32 @llvm.nvvm.clz.i(i32 %a0)
  ret i32 %r
}

define i32 @f3(i32 %a0) {
  %r = call i32 @llvm.nvvm.popc.i(i32 %a0)
  ret i32 %r
}

define i16 @f4(i16 %a0, i16 %a1) {
  %r = call i16 @llvm.nvvm.max.s(i16 %a0, i16 %a1)
  ret i16 %r
}

define i32 @f5(i32 %a0, i32 %a1) {
  %r = call i32 @llvm.nvvm.max.i(i32 %a0, i32 %a1)
  ret i32 %r
}

define i64 @f6(i64 %a0, i64 %a1) {
  %r = call i64 @llvm.nvvm.max.ll(i64 %a0, i64 %a1)
  ret i64 %r
}

define i16 @f7(i16 %a0, i16 %a1) {
  %r = call i16 @llvm.nvvm.max.us(i16 %a0, i16 %a1)
  ret i16 %r
}

define i32 @f8(i32 %a0, i32 %a1) {
  %r = call i32 @llvm.nvvm.max.ui(i32 %a0, i32 %a1)
  ret i32 %r
}

define i64 @f9(i64 %a0, i64 %a1) {
  %r = call i64 @llvm.nvvm.max.ull(i64 %a0, i64 %a1)
  ret i64 %r
}

define i16 @f10(i16 %a0, i16 %a1) {
  %r = call i16 @llvm.nvvm.min.s(i16 %a0, i16 %a1)
  ret i16 %r
}

define i32 @f11(i32 %a0, i32 %a1) {
  %r = call i32 @llvm.nvvm.min.i(i32 %a0, i32 %a1)
  ret i32 %r
}

define i64 @f12(i64 %a0, i64 %a1) {
  %r = call i64 @llvm.nvvm.min.ll(i64 %a0, i64 %a1)
  ret i64 %r
}

define i16 @f13(i16 %a0, i16 %a1) {
  %r = call i16 @llvm.nvvm.min.us(i16 %a0, i16 %a1)
  ret i16 %r
}

define i32 @f14(i32 %a0, i32 %a1) {
  %r = call i32 @llvm.nvvm.min.ui(i32 %a0, i32 %a1)
  ret i32 %r
}

define i64 @f15(i64 %a0, i64 %a1) {
  %r = call i64 @llvm.nvvm.min.ull(i64 %a0, i64 %a1)
  ret i64 %r
}

define i16 @f16(i16 %a0, i16 %a1, i16 %a2) {
  %r = call i16 @llvm.nvvm.fma.rn.bf16(i16 %a0, i16 %a1, i16 %a2)
  ret i16 %r
}

define i32 @f17(i32 %a0, i32 %a1, i32 %a2) {
  %r = call i32 @llvm.nvvm.fma.rn.bf16x2(i32 %a0, i32 %a1, i32 %a2)
  ret i32 %r
}

define i16 @f18(i16 %a0, i16 %a1, i16 %a2) {
  %r = call i16 @llvm.nvvm.fma.rn.ftz.bf16(i16 %a0, i16 %a1, i16 %a2)
  ret i16 %r
}

define i32 @f19(i32 %a0, i32 %a1, i32 %a2) {
  %r = call i32 @llvm.nvvm.fma.rn.ftz.bf16x2(i32 %a0, i32 %a1, i32 %a2)
  ret i32 %r
}

define i16 @f20(i16 %a0, i16 %a1, i16 %a2) {
  %r = call i16 @llvm.nvvm.fma.rn.ftz.relu.bf16(i16 %a0, i16 %a1, i16 %a2)
  ret i16 %r
}

define i32 @f21(i32 %a0, i32 %a1, i32 %a2) {
  %r = call i32 @llvm.nvvm.fma.rn.ftz.relu.bf16x2(i32 %a0, i32 %a1, i32 %a2)
  ret i32 %r
}

define i16 @f22(i16 %a0, i16 %a1, i16 %a2) {
  %r = call i16 @llvm.nvvm.fma.rn.ftz.sat.bf16(i16 %a0, i16 %a1, i16 %a2)
  ret i16 %r
}

define i32 @f23(i32 %a0, i32 %a1, i32 %a2) {
  %r = call i32 @llvm.nvvm.fma.rn.ftz.sat.bf16x2(i32 %a0, i32 %a1, i32 %a2)
  ret i32 %r
}

define i16 @f24(i16 %a0, i16 %a1, i16 %a2) {
  %r = call i16 @llvm.nvvm.fma.rn.relu.bf16(i16 %a0, i16 %a1, i16 %a2)
  ret i16 %r
}

define i32 @f25(i32 %a0, i32 %a1, i32 %a2) {
  %r = call i32 @llvm.nvvm.fma.rn.relu.bf16x2(i32 %a0, i32 %a1, i32 %a2)
  ret i32 %r
}

define i16 @f26(i16 %a0, i16 %a1, i16 %a2) {
  %r = call i16 @llvm.nvvm.fma.rn.sat.bf16(i16 %a0, i16 %a1, i16 %a2)
  ret i16 %r
}

define i32 @f27(i32 %a0, i32 %a1, i32 %a2) {
  %r = call i32 @llvm.nvvm.fma.rn.sat.bf16x2(i32 %a0, i32 %a1, i32 %a2)
  ret i32 %r
}

define i16 @f28(i16 %a0, i16 %a1) {
  %r = call i16 @llvm.nvvm.fmax.bf16(i16 %a0, i16 %a1)
  ret i16 %r
}

define i32 @f29(i32 %a0, i32 %a1) {
  %r = call i32 @llvm.nvvm.fmax.bf16x2(i32 %a0, i32 %a1)
  ret i32 %r
}

define i16 @f30(i16 %a0, i16 %a1) {
  %r = call i16 @llvm.nvvm.fmax.ftz.bf16(i16 %a0, i16 %a1)
  ret i16 %r
}

define i32 @f31(i32 %a0, i32 %a1) {
  %r = call i32 @llvm.nvvm.fmax.ftz.bf16x2(i32 %a0, i32 %a1)
  ret i32 %r
}

define i16 @f32(i16 %a0, i16 %a1) {
  %r = call i16 @llvm.nvvm.fmax.ftz.nan.bf16(i16 %a0, i16 %a1)
  ret i16 %r
}

define i32 @f33(i32 %a0, i32 %a1) {
  %r = call i32 @llvm.nvvm.fmax.ftz.nan.bf16x2(i32 %a0, i32 %a1)
  ret i32 %r
}

define i16 @f34(i16 %a0, i16 %a1) {
  %r = call i16 @llvm.nvvm.fmax.ftz.nan.xorsign.abs.bf16(i16 %a0, i16 %a1)
  ret i16 %r
}

define i32 @f35(i32 %a0, i32 %a1) {
  %r = call i32 @llvm.nvvm.fmax.ftz.nan.xorsign.abs.bf16x2(i32 %a0, i32 %a1)
  ret i32 %r
}

define i16 @f36(i16 %a0, i16 %a1) {
  %r = call i16 @llvm.nvvm.fmax.ftz.xorsign.abs.bf16(i16 %a0, i16 %a1)
  ret i16 %r
}

define i32 @f37(i32 %a0, i32 %a1) {
  %r = call i32 @llvm.nvvm.fmax.ftz.xorsign.abs.bf16x2(i32 %a0, i32 %a1)
  ret i32 %r
}

define i16 @f38(i16 %a0, i16 %a1) {
  %r = call i16 @llvm.nvvm.fmax.nan.bf16(i16 %a0, i16 %a1)
  ret i16 %r
}

define i32 @f39(i32 %a0, i32 %a1) {
  %r = call i32 @llvm.nvvm.fmax.nan.bf16x2(i32 %a0, i32 %a1)
  ret i32 %r
}

define i16 @f40(i16 %a0, i16 %a1) {
  %r = call i16 @llvm.nvvm.fmax.nan.xorsign.abs.bf16(i16 %a0, i16 %a1)
  ret i16 %r
}

define i32 @f41(i32 %a0, i32 %a1) {
  %r = call i32 @llvm.nvvm.fmax.nan.xorsign.abs.bf16x2(i32 %a0, i32 %a1)
  ret i32 %r
}

define i16 @f42(i16 %a0, i16 %a1) {
  %r = call i16 @llvm.nvvm.fmax.xorsign.abs.bf16(i16 %a0, i16 %a1)
  ret i16 %r
}

define i32 @f43(i32 %a0, i32 %a1) {
  %r = call i32 @llvm.nvvm.fmax.xorsign.abs.bf16x2(i32 %a0, i32 %a1)
  ret i32 %r
}

define i16 @f44(i16 %a0, i16 %a1) {
  %r = call i16 @llvm.nvvm.fmin.bf16(i16 %a0, i16 %a1)
  ret i16 %r
}

define i32 @f45(i32 %a0, i32 %a1) {
  %r = call i32 @llvm.nvvm.fmin.bf16x2(i32 %a0, i32 %a1)
  ret i32 %r
}

define i16 @f46(i16 %a0, i16 %a1) {
  %r = call i16 @llvm.nvvm.fmin.ftz.bf16(i16 %a0, i16 %a1)
  ret i16 %r
}

define i32 @f47(i32 %a0, i32 %a1) {
  %r = call i32 @llvm.nvvm.fmin.ftz.bf16x2(i32 %a0, i32 %a1)
  ret i32 %r
}

define i16 @f48(i16 %a0, i16 %a1) {
  %r = call i16 @llvm.nvvm.fmin.nan.xorsign.abs.bf16(i16 %a0, i16 %a1)
  ret i16 %r
}

define i32 @f49(i32 %a0, i32 %a1) {
  %r = call i32 @llvm.nvvm.fmin.nan.xorsign.abs.bf16x2(i32 %a0, i32 %a1)
  ret i32 %r
}

define i16 @f50(i16 %a0) {
  %r = call i16 @llvm.nvvm.neg.bf16(i16 %a0)
  ret i16 %r
}

define i32 @f51(i32 %a0) {
  %r = call i32 @llvm.nvvm.neg.bf16x2(i32 %a0)
  ret i32 %r
}

define i32 @f52(i32 %a0) {
  %r = call i32 @llvm.nvvm.abs.i(i32 %a0)
  ret i32 %r
}

define i64 @f53(i64 %a0) {
  %r = call i64 @llvm.nvvm.abs.ll(i64 %a0)
  ret i64 %r
}

define i16 @f54(i16 %a0) {
  %r = call i16 @llvm.nvvm.abs.bf16(i16 %a0)
  ret i16 %r
}

define i32 @f55(i32 %a0) {
  %r = call i32 @llvm.nvvm.abs.bf16x2(i32 %a0)
  ret i32 %r
}

define float @f56(float %a0) {
  %r = call float @llvm.nvvm.fabs.f(float %a0)
  ret float %r
}

define float @f57(float %a0) {
  %r = call float @llvm.nvvm.fabs.ftz.f(float %a0)
  ret float %r
}

define double @f58(double %a0) {
  %r = call double @llvm.nvvm.fabs.d(double %a0)
  ret double %r
}

define float @f59(float %a0) {
  %r = call float @llvm.nvvm.ex2.approx.f(float %a0)
  ret float %r
}

define float @f60(float %a0) {
  %r = call float @llvm.nvvm.ex2.approx.ftz.f(float %a0)
  ret float %r
}

define double @f61(double %a0) {
  %r = call double @llvm.nvvm.ex2.approx.d(double %a0)
  ret double %r
}

define <2 x half> @f62(<2 x half> %a0) {
  %r = call <2 x half> @llvm.nvvm.ex2.approx.f16x2(<2 x half> %a0)
  ret <2 x half> %r
}

define float @f63(ptr %a0, float %a1) {
  %r = call float @llvm.nvvm.atomic.load.add.f32.p0(ptr %a0, float %a1)
  ret float %r
}

define double @f64(ptr addrspace(1) %a0, double %a1) {
  %r = call double @llvm.nvvm.atomic.load.add.f64.p1(ptr addrspace(1) %a0, double %a1)
  ret double %r
}

define i32 @f65(ptr %a0, i32 %a1) {
  %r = call i32 @llvm.nvvm.atomic.load.inc.32.p0(ptr %a0, i32 %a1)
  ret i32 %r
}

define i32 @f66(ptr addrspace(3) %a0, i32 %a1) {
  %r = call i32 @llvm.nvvm.atomic.load.dec.32.p3(ptr addrspace(3) %a0, i32 %a1)
  ret i32 %r
}

define i32 @f67(float %a0) {
  %r = call i32 @llvm.nvvm.bitcast.f2i(float %a0)
  ret i32 %r
}

define float @f68(i32 %a0) {
  %r = call float @llvm.nvvm.bitcast.i2f(i32 %a0)
  ret float %r
}

define double @f69(i64 %a0) {
  %r = call double @llvm.nvvm.bitcast.ll2d(i64 %a0)
  ret double %r
}

define i64 @f70(double %a0) {
  %r = call i64 @llvm.nvvm.bitcast.d2ll(double %a0)
  ret i64 %r
}

define i32 @f71(i32 %a0, i32 %a1) {
  %r = call i32 @llvm.nvvm.rotate.b32(i32 %a0, i32 %a1)
  ret i32 %r
}

define i64 @f72(i64 %a0, i32 %a1) {
  %r = call i64 @llvm.nvvm.rotate.b64(i64 %a0, i32 %a1)
  ret i64 %r
}

define i64 @f73(i64 %a0, i32 %a1) {
  %r = call i64 @llvm.nvvm.rotate.right.b64(i64 %a0, i32 %a1)
  ret i64 %r
}

define i64 @f74(i64 %a0) {
  %r = call i64 @llvm.nvvm.swap.lo.hi.b64(i64 %a0)
  ret i64 %r
}

define ptr addrspace(3) @f75(ptr %a0) {
  %r = call ptr addrspace(3) @llvm.nvvm.ptr.gen.to.shared.p3.p0(ptr %a0)
  ret ptr addrspace(3) %r
}

define ptr @f76(ptr addrspace(5) %a0) {
  %r = call ptr @llvm.nvvm.ptr.local.to.gen.p0.p5(ptr addrspace(5) %a0)
  ret ptr %r
}

define i32 @f77(ptr %a0) {
  %r = call i32 @llvm.nvvm.ldg.global.i.i32.p0(ptr %a0, i32 4)
  ret i32 %r
}

define float @f78(ptr addrspace(1) %a0) {
  %r = call float @llvm.nvvm.ldg.global.f.f32.p1(ptr addrspace(1) %a0, i32 16)
  ret float %r
}

define float @f79(float %a0) {
  %r = call float @llvm.nvvm.tanh.approx.f32(float %a0)
  ret float %r
}

define float @f80(i16 %a0) {
  %r = call float @llvm.nvvm.h2f(i16 %a0)
  ret float %r
}

define i32 @f81(i64 %a0) {
  %r = call i32 @llvm.nvvm.clz.ll(i64 %a0)
  ret i32 %r
}

define i32 @f82(i64 %a0) {
  %r = call i32 @llvm.nvvm.popc.ll(i64 %a0)
  ret i32 %r
}

define void @f83() {
  call void @llvm.nvvm.barrier0()
  ret void
}

define void @f84(i32 %a0) {
  call void @llvm.nvvm.barrier.n(i32 %a0)
  ret void
}

define void @f85(i32 %a0) {
  call void @llvm.nvvm.bar.sync(i32 %a0)
  ret void
}

define void @f86(i32 %a0, i32 %a1) {
  call void @llvm.nvvm.barrier(i32 %a0, i32 %a1)
  ret void
}

define void @f87(i32 %a0) {
  call void @llvm.nvvm.barrier.sync(i32 %a0)
  ret void
}

define void @f88(i32 %a0, i32 %a1) {
  call void @llvm.nvvm.barrier.sync.cnt(i32 %a0, i32 %a1)
  ret void
}

define i32 @f89(i32 %a0) {
  %r = call i32 @llvm.nvvm.barrier0.popc(i32 %a0)
  ret i32 %r
}

define i32 @f90(i32 %a0) {
  %r = call i32 @llvm.nvvm.barrier0.and(i32 %a0)
  ret i32 %r
}

define i32 @f91(i32 %a0) {
  %r = call i32 @llvm.nvvm.barrier0.or(i32 %a0)
  ret i32 %r
}

define ptr addrspace(3) @f92(ptr addrspace(3) %a0, i32 %a1) {
  %r = call ptr addrspace(3) @llvm.nvvm.mapa.shared.cluster(ptr addrspace(3) %a0, i32 %a1)
  ret ptr addrspace(3) %r
}

define void @f93(ptr addrspace(3) %a0, ptr addrspace(3) %a1, ptr addrspace(1) %a2, i32 %a3, i16 %a4, i64 %a5) {
  call void @llvm.nvvm.cp.async.bulk.global.to.shared.cluster(ptr addrspace(3) %a0, ptr addrspace(3) %a1, ptr addrspace(1) %a2, i32 %a3, i16 %a4, i64 %a5, i1 true, i1 false)
  ret void
}

define void @f94(ptr addrspace(3) %a0, ptr addrspace(3) %a1, ptr addrspace(3) %a2, i32 %a3) {
  call void @llvm.nvvm.cp.async.bulk.shared.cta.to.cluster(ptr addrspace(3) %a0, ptr addrspace(3) %a1, ptr addrspace(3) %a2, i32 %a3)
  ret void
}

define void @f95(ptr addrspace(3) %a0, ptr addrspace(3) %a1, ptr %a2, i32 %a3, i16 %a4, i64 %a5) {
  call void @llvm.nvvm.cp.async.bulk.tensor.g2s.tile.1d(ptr addrspace(3) %a0, ptr addrspace(3) %a1, ptr %a2, i32 %a3, i16 %a4, i64 %a5, i1 true, i1 false)
  ret void
}

define void @f96(ptr addrspace(7) %a0, ptr addrspace(3) %a1, ptr %a2, i32 %a3, i32 %a4, i16 %a5, i64 %a6) {
  call void @llvm.nvvm.cp.async.bulk.tensor.g2s.tile.2d(ptr addrspace(7) %a0, ptr addrspace(3) %a1, ptr %a2, i32 %a3, i32 %a4, i16 %a5, i64 %a6, i1 true, i1 false)
  ret void
}

define void @f97(ptr addrspace(3) %a0, ptr addrspace(3) %a1, ptr %a2, i32 %a3, i32 %a4, i32 %a5, i16 %a6, i64 %a7) {
  call void @llvm.nvvm.cp.async.bulk.tensor.g2s.tile.3d(ptr addrspace(3) %a0, ptr addrspace(3) %a1, ptr %a2, i32 %a3, i32 %a4, i32 %a5, i16 %a6, i64 %a7, i1 true, i1 false)
  ret void
}

define void @f98(ptr addrspace(7) %a0, ptr addrspace(3) %a1, ptr %a2, i32 %a3, i32 %a4, i32 %a5, i32 %a6, i16 %a7, i64 %a8) {
  call void @llvm.nvvm.cp.async.bulk.tensor.g2s.tile.4d(ptr addrspace(7) %a0, ptr addrspace(3) %a1, ptr %a2, i32 %a3, i32 %a4, i32 %a5, i32 %a6, i16 %a7, i64 %a8, i1 true, i1 false)
  ret void
}

define void @f99(ptr addrspace(3) %a0, ptr addrspace(3) %a1, ptr %a2, i32 %a3, i32 %a4, i32 %a5, i32 %a6, i32 %a7, i16 %a8, i64 %a9) {
  call void @llvm.nvvm.cp.async.bulk.tensor.g2s.tile.5d(ptr addrspace(3) %a0, ptr addrspace(3) %a1, ptr %a2, i32 %a3, i32 %a4, i32 %a5, i32 %a6, i32 %a7, i16 %a8, i64 %a9, i1 true, i1 false)
  ret void
}

define void @f100(ptr addrspace(3) %a0, ptr addrspace(3) %a1, ptr %a2, i32 %a3, i32 %a4, i32 %a5, i16 %a6, i16 %a7, i64 %a8) {
  call void @llvm.nvvm.cp.async.bulk.tensor.g2s.im2col.3d(ptr addrspace(3) %a0, ptr addrspace(3) %a1, ptr %a2, i32 %a3, i32 %a4, i32 %a5, i16 %a6, i16 %a7, i64 %a8, i1 true, i1 false)
  ret void
}

define void @f101(ptr addrspace(7) %a0, ptr addrspace(3) %a1, ptr %a2, i32 %a3, i32 %a4, i32 %a5, i32 %a6, i16 %a7, i16 %a8, i16 %a9, i64 %a10) {
  call void @llvm.nvvm.cp.async.bulk.tensor.g2s.im2col.4d(ptr addrspace(7) %a0, ptr addrspace(3) %a1, ptr %a2, i32 %a3, i32 %a4, i32 %a5, i32 %a6, i16 %a7, i16 %a8, i16 %a9, i64 %a10, i1 true, i1 false)
  ret void
}

define void @f102(ptr addrspace(3) %a0, ptr addrspace(3) %a1, ptr %a2, i32 %a3, i32 %a4, i32 %a5, i32 %a6, i32 %a7, i16 %a8, i16 %a9, i16 %a10, i16 %a11, i64 %a12) {
  call void @llvm.nvvm.cp.async.bulk.tensor.g2s.im2col.5d(ptr addrspace(3) %a0, ptr addrspace(3) %a1, ptr %a2, i32 %a3, i32 %a4, i32 %a5, i32 %a6, i32 %a7, i16 %a8, i16 %a9, i16 %a10, i16 %a11, i64 %a12, i1 true, i1 false)
  ret void
}

declare i32 @llvm.nvvm.brev32(i32)
declare i64 @llvm.nvvm.brev64(i64)
declare i32 @llvm.nvvm.popc.i(i32)
declare i16 @llvm.nvvm.max.s(i16, i16)
declare i64 @llvm.nvvm.max.ll(i64, i64)
declare i16 @llvm.nvvm.max.us(i16, i16)
declare i64 @llvm.nvvm.max.ull(i64, i64)
declare i16 @llvm.nvvm.min.s(i16, i16)
declare i64 @llvm.nvvm.min.ll(i64, i64)
declare i16 @llvm.nvvm.min.us(i16, i16)
declare i64 @llvm.nvvm.min.ull(i64, i64)
declare i16 @llvm.nvvm.fma.rn.bf16(i16, i16, i16)
declare i16 @llvm.nvvm.fma.rn.ftz.bf16(i16, i16, i16)
declare i32 @llvm.nvvm.fma.rn.ftz.bf16x2(i32, i32, i32)
declare i32 @llvm.nvvm.fma.rn.ftz.relu.bf16x2(i32, i32, i32)
declare i16 @llvm.nvvm.fma.rn.ftz.sat.bf16(i16, i16, i16)
declare i16 @llvm.nvvm.fma.rn.relu.bf16(i16, i16, i16)
declare i32 @llvm.nvvm.fma.rn.relu.bf16x2(i32, i32, i32)
declare i32 @llvm.nvvm.fma.rn.sat.bf16x2(i32, i32, i32)
declare i16 @llvm.nvvm.fmax.bf16(i16, i16)
declare i16 @llvm.nvvm.fmax.ftz.bf16(i16, i16)
declare i32 @llvm.nvvm.fmax.ftz.bf16x2(i32, i32)
declare i32 @llvm.nvvm.fmax.ftz.nan.bf16x2(i32, i32)
declare i16 @llvm.nvvm.fmax.ftz.nan.xorsign.abs.bf16(i16, i16)
declare i16 @llvm.nvvm.fmax.ftz.xorsign.abs.bf16(i16, i16)
declare i32 @llvm.nvvm.fmax.ftz.xorsign.abs.bf16x2(i32, i32)
declare i32 @llvm.nvvm.fmax.nan.bf16x2(i32, i32)
declare i16 @llvm.nvvm.fmax.nan.xorsign.abs.bf16(i16, i16)
declare i16 @llvm.nvvm.fmax.xorsign.abs.bf16(i16, i16)
declare i32 @llvm.nvvm.fmax.xorsign.abs.bf16x2(i32, i32)
declare i32 @llvm.nvvm.fmin.bf16x2(i32, i32)
declare i16 @llvm.nvvm.fmin.ftz.bf16(i16, i16)
declare i16 @llvm.nvvm.fmin.nan.xorsign.abs.bf16(i16, i16)
declare i32 @llvm.nvvm.fmin.nan.xorsign.abs.bf16x2(i32, i32)
declare i32 @llvm.nvvm.neg.bf16x2(i32)
declare i32 @llvm.nvvm.abs.i(i32)
declare i16 @llvm.nvvm.abs.bf16(i16)
declare i32 @llvm.nvvm.abs.bf16x2(i32)
declare float @llvm.nvvm.fabs.ftz.f(float)
declare double @llvm.nvvm.fabs.d(double)
declare float @llvm.nvvm.ex2.approx.ftz.f(float)
declare double @llvm.nvvm.ex2.approx.d(double)
declare float @llvm.nvvm.atomic.load.add.f32.p0(ptr, float)
declare double @llvm.nvvm.atomic.load.add.f64.p1(ptr addrspace(1), double)
declare i32 @llvm.nvvm.atomic.load.dec.32.p3(ptr addrspace(3), i32)
declare i32 @llvm.nvvm.bitcast.f2i(float)
declare double @llvm.nvvm.bitcast.ll2d(i64)
declare i64 @llvm.nvvm.bitcast.d2ll(double)
declare i64 @llvm.nvvm.rotate.b64(i64, i32)
declare i64 @llvm.nvvm.rotate.right.b64(i64, i32)
declare ptr addrspace(3) @llvm.nvvm.ptr.gen.to.shared.p3.p0(ptr)
declare ptr @llvm.nvvm.ptr.local.to.gen.p0.p5(ptr addrspace(5))
declare float @llvm.nvvm.ldg.global.f.f32.p1(ptr addrspace(1), i32)
declare float @llvm.nvvm.tanh.approx.f32(float)
declare i32 @llvm.nvvm.clz.ll(i64)
declare i32 @llvm.nvvm.popc.ll(i64)
declare void @llvm.nvvm.barrier.n(i32)
declare void @llvm.nvvm.bar.sync(i32)
declare void @llvm.nvvm.barrier.sync(i32)
declare void @llvm.nvvm.barrier.sync.cnt(i32, i32)
declare i32 @llvm.nvvm.barrier0.and(i32)
declare i32 @llvm.nvvm.barrier0.or(i32)
declare void @llvm.nvvm.cp.async.bulk.global.to.shared.cluster(ptr addrspace(3), ptr addrspace(3), ptr addrspace(1), i32, i16, i64, i1, i1)
declare void @llvm.nvvm.cp.async.bulk.shared.cta.to.cluster(ptr addrspace(3), ptr addrspace(3), ptr addrspace(3), i32)
declare void @llvm.nvvm.cp.async.bulk.tensor.g2s.tile.2d(ptr addrspace(7), ptr addrspace(3), ptr, i32, i32, i16, i64, i1, i1)
declare void @llvm.nvvm.cp.async.bulk.tensor.g2s.tile.3d(ptr addrspace(3), ptr addrspace(3), ptr, i32, i32, i32, i16, i64, i1, i1)
declare void @llvm.nvvm.cp.async.bulk.tensor.g2s.tile.5d(ptr addrspace(3), ptr addrspace(3), ptr, i32, i32, i32, i32, i32, i16, i64, i1, i1)
declare void @llvm.nvvm.cp.async.bulk.tensor.g2s.im2col.3d(ptr addrspace(3), ptr addrspace(3), ptr, i32, i32, i32, i16, i16, i64, i1, i1)
declare void @llvm.nvvm.cp.async.bulk.tensor.g2s.im2col.5d(ptr addrspace(3), ptr addrspace(3), ptr, i32, i32, i32, i32, i32, i16, i16, i16, i16, i64, i1, i1)

define void @annotated(i32 %a, ptr %b, ptr %c) {
  ret void
}

@global = global i32 0

!nvvm.annotations = !{!0, !1, !0, !2, !3, !4, !7}
!0 = !{ptr @annotated, !"kernel", i32 1, !"maxntidx", i32 8, !"maxntidz", i32 2}
!1 = !{ptr @annotated, !"reqntidy", i32 4, !"cluster_dim_x", i32 3, !"maxclusterrank", i32 5, !"minctasm", i32 6, !"maxnreg", i32 7}
!2 = !{ptr @annotated, !"align", i32 65544, !"align", i32 131080, !"something", i32 1}
!3 = !{ptr @global, !"texture", i32 1}
!4 = !{ptr @annotated, !"grid_constant", !5}
!5 = !{i32 2, i32 3}
!6 = !{i32 1}
!7 = !{null, !"kernel", i32 1}
