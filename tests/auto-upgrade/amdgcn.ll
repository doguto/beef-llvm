; Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
; under the Apache License v2.0 with LLVM Exceptions.
; See LICENSE for license information.
; SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
; Old intrinsics of AMDGCN.

define i32 @f0(i32 %a0, i32 %a1, i32 %a2) {
  %r = call i32 @llvm.amdgcn.alignbit.i32(i32 %a0, i32 %a1, i32 %a2)
  ret i32 %r
}

define i32 @f1(i32 %a0, i32 %a1, i32 %a2) {
  %r = call i32 @llvm.amdgcn.alignbit(i32 %a0, i32 %a1, i32 %a2)
  ret i32 %r
}

define float @f2(float %a0, i32 %a1) {
  %r = call float @llvm.amdgcn.ldexp.f32(float %a0, i32 %a1)
  ret float %r
}

define i32 @f3(ptr %a0, i32 %a1) {
  %r = call i32 @llvm.amdgcn.atomic.inc.i32.p0(ptr %a0, i32 %a1, i32 2, i32 0, i1 false)
  ret i32 %r
}

define i32 @f4(ptr addrspace(1) %a0, i32 %a1) {
  %r = call i32 @llvm.amdgcn.atomic.inc.i32.p1(ptr addrspace(1) %a0, i32 %a1, i32 4, i32 0, i1 true)
  ret i32 %r
}

define i32 @f5(ptr addrspace(3) %a0, i32 %a1) {
  %r = call i32 @llvm.amdgcn.atomic.inc.i32.p3(ptr addrspace(3) %a0, i32 %a1, i32 6, i32 0, i1 false)
  ret i32 %r
}

define i32 @f6(ptr %a0, i32 %a1) {
  %r = call i32 @llvm.amdgcn.atomic.dec.i32.p0(ptr %a0, i32 %a1, i32 2, i32 0, i1 false)
  ret i32 %r
}

define i32 @f7(ptr addrspace(1) %a0, i32 %a1) {
  %r = call i32 @llvm.amdgcn.atomic.dec.i32.p1(ptr addrspace(1) %a0, i32 %a1, i32 4, i32 0, i1 true)
  ret i32 %r
}

define i32 @f8(ptr addrspace(3) %a0, i32 %a1) {
  %r = call i32 @llvm.amdgcn.atomic.dec.i32.p3(ptr addrspace(3) %a0, i32 %a1, i32 6, i32 0, i1 false)
  ret i32 %r
}

define i32 @f9(ptr %a0, i32 %a1) {
  %r = call i32 @llvm.amdgcn.atomic.cond.sub.u32.i32.p0(ptr %a0, i32 %a1, i32 2, i32 0, i1 false)
  ret i32 %r
}

define i32 @f10(ptr addrspace(1) %a0, i32 %a1) {
  %r = call i32 @llvm.amdgcn.atomic.cond.sub.u32.i32.p1(ptr addrspace(1) %a0, i32 %a1, i32 4, i32 0, i1 true)
  ret i32 %r
}

define i32 @f11(ptr addrspace(3) %a0, i32 %a1) {
  %r = call i32 @llvm.amdgcn.atomic.cond.sub.u32.i32.p3(ptr addrspace(3) %a0, i32 %a1, i32 6, i32 0, i1 false)
  ret i32 %r
}

define i32 @f12(ptr %a0, i32 %a1) {
  %r = call i32 @llvm.amdgcn.atomic.csub.i32.p0(ptr %a0, i32 %a1, i32 2, i32 0, i1 false)
  ret i32 %r
}

define i32 @f13(ptr addrspace(1) %a0, i32 %a1) {
  %r = call i32 @llvm.amdgcn.atomic.csub.i32.p1(ptr addrspace(1) %a0, i32 %a1, i32 4, i32 0, i1 true)
  ret i32 %r
}

define i32 @f14(ptr addrspace(3) %a0, i32 %a1) {
  %r = call i32 @llvm.amdgcn.atomic.csub.i32.p3(ptr addrspace(3) %a0, i32 %a1, i32 6, i32 0, i1 false)
  ret i32 %r
}

define float @f15(ptr addrspace(3) %a0, float %a1) {
  %r = call float @llvm.amdgcn.ds.fadd.f32(ptr addrspace(3) %a0, float %a1, i32 0, i32 0, i1 false)
  ret float %r
}

define float @f16(ptr addrspace(1) %a0, float %a1) {
  %r = call float @llvm.amdgcn.global.atomic.fadd.f32.p1.f32(ptr addrspace(1) %a0, float %a1)
  ret float %r
}

define double @f17(ptr %a0, double %a1) {
  %r = call double @llvm.amdgcn.flat.atomic.fadd.f64.p0.f64(ptr %a0, double %a1)
  ret double %r
}

define float @f18(ptr addrspace(3) %a0, float %a1) {
  %r = call float @llvm.amdgcn.ds.fmin.f32(ptr addrspace(3) %a0, float %a1, i32 0, i32 0, i1 false)
  ret float %r
}

define float @f19(ptr addrspace(1) %a0, float %a1) {
  %r = call float @llvm.amdgcn.global.atomic.fmin.f32.p1.f32(ptr addrspace(1) %a0, float %a1)
  ret float %r
}

define double @f20(ptr %a0, double %a1) {
  %r = call double @llvm.amdgcn.flat.atomic.fmin.f64.p0.f64(ptr %a0, double %a1)
  ret double %r
}

define float @f21(ptr addrspace(3) %a0, float %a1) {
  %r = call float @llvm.amdgcn.ds.fmax.f32(ptr addrspace(3) %a0, float %a1, i32 0, i32 0, i1 false)
  ret float %r
}

define float @f22(ptr addrspace(1) %a0, float %a1) {
  %r = call float @llvm.amdgcn.global.atomic.fmax.f32.p1.f32(ptr addrspace(1) %a0, float %a1)
  ret float %r
}

define double @f23(ptr %a0, double %a1) {
  %r = call double @llvm.amdgcn.flat.atomic.fmax.f64.p0.f64(ptr %a0, double %a1)
  ret double %r
}

define <2 x i16> @f24(ptr addrspace(3) %a0, <2 x i16> %a1) {
  %r = call <2 x i16> @llvm.amdgcn.ds.fadd.v2bf16(ptr addrspace(3) %a0, <2 x i16> %a1)
  ret <2 x i16> %r
}

define double @f25(ptr addrspace(1) %a0, double %a1) {
  %r = call double @llvm.amdgcn.global.atomic.fmin.num.f64.p1.f64(ptr addrspace(1) %a0, double %a1)
  ret double %r
}

declare i32 @llvm.amdgcn.alignbit.i32(i32, i32, i32)
declare i32 @llvm.amdgcn.alignbit(i32, i32, i32)
declare i32 @llvm.amdgcn.atomic.inc.i32.p0(ptr, i32, i32, i32, i1)
declare i32 @llvm.amdgcn.atomic.inc.i32.p1(ptr addrspace(1), i32, i32, i32, i1)
declare i32 @llvm.amdgcn.atomic.dec.i32.p0(ptr, i32, i32, i32, i1)
declare i32 @llvm.amdgcn.atomic.dec.i32.p1(ptr addrspace(1), i32, i32, i32, i1)
declare i32 @llvm.amdgcn.atomic.cond.sub.u32.i32.p0(ptr, i32, i32, i32, i1)
declare i32 @llvm.amdgcn.atomic.cond.sub.u32.i32.p1(ptr addrspace(1), i32, i32, i32, i1)
declare i32 @llvm.amdgcn.atomic.csub.i32.p0(ptr, i32, i32, i32, i1)
declare i32 @llvm.amdgcn.atomic.csub.i32.p1(ptr addrspace(1), i32, i32, i32, i1)
declare float @llvm.amdgcn.ds.fadd.f32(ptr addrspace(3), float, i32, i32, i1)
declare float @llvm.amdgcn.global.atomic.fadd.f32.p1.f32(ptr addrspace(1), float)
declare float @llvm.amdgcn.ds.fmin.f32(ptr addrspace(3), float, i32, i32, i1)
declare float @llvm.amdgcn.global.atomic.fmin.f32.p1.f32(ptr addrspace(1), float)
declare float @llvm.amdgcn.ds.fmax.f32(ptr addrspace(3), float, i32, i32, i1)
declare float @llvm.amdgcn.global.atomic.fmax.f32.p1.f32(ptr addrspace(1), float)
declare <2 x i16> @llvm.amdgcn.ds.fadd.v2bf16(ptr addrspace(3), <2 x i16>)
declare double @llvm.amdgcn.global.atomic.fmin.num.f64.p1.f64(ptr addrspace(1), double)
