; Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
; under the Apache License v2.0 with LLVM Exceptions.
; See LICENSE for license information.
; SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
; Vector and mask registers as operands of inline assembly.
target triple = "x86_64-pc-linux-gnu"

@format = private constant [13 x i8] c"%g %g %d %d\0A\00"

declare i32 @printf(ptr, ...)

define void @ymm(ptr %pa, ptr %pb, ptr %pr) #0 {
  %a = load <8 x float>, ptr %pa
  %b = load <8 x float>, ptr %pb
  %x = call <8 x float> asm "vaddps $1, $2, $0", "=x,x,x,~{ymm0},~{ymm1},~{ymm2}"(<8 x float> %a, <8 x float> %b)
  %y = call <8 x float> asm "vmulps ${1:t}, $2, $0", "=x,x,0"(<8 x float> %x, <8 x float> %a)
  store <8 x float> %y, ptr %pr
  ret void
}

define i32 @main() {
  %a = alloca <8 x float>, align 32
  %b = alloca <8 x float>, align 32
  store <8 x float> <float 1.0, float 2.0, float 3.0, float 4.0, float 5.0, float 6.0, float 7.0, float 8.0>, ptr %a
  store <8 x float> <float 0.5, float 0.25, float 0.125, float 1.0, float 2.0, float 3.0, float 4.0, float 5.0>, ptr %b
  call void @ymm(ptr %a, ptr %b, ptr %b)
  %r = load <8 x float>, ptr %b
  %first = extractelement <8 x float> %r, i32 0
  %last = extractelement <8 x float> %r, i32 7
  %d0 = fpext float %first to double
  %d1 = fpext float %last to double
  %printed = call i32 (ptr, ...) @printf(ptr @format, double %d0, double %d1, i32 0, i32 0)
  ret i32 0
}

attributes #0 = { "target-features"="+avx" }
