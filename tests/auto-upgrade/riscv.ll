; Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
; under the Apache License v2.0 with LLVM Exceptions.
; See LICENSE for license information.
; SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
; Old intrinsics of RISC-V.

define i32 @f0(i32 %a0, i32 %a1) {
  %r = call i32 @llvm.riscv.aes32dsi(i32 %a0, i32 %a1, i8 1)
  ret i32 %r
}

define i32 @f1(i32 %a0, i32 %a1) {
  %r = call i32 @llvm.riscv.aes32dsmi(i32 %a0, i32 %a1, i8 1)
  ret i32 %r
}

define i32 @f2(i32 %a0, i32 %a1) {
  %r = call i32 @llvm.riscv.aes32esi(i32 %a0, i32 %a1, i8 1)
  ret i32 %r
}

define i32 @f3(i32 %a0, i32 %a1) {
  %r = call i32 @llvm.riscv.aes32esmi(i32 %a0, i32 %a1, i8 1)
  ret i32 %r
}

define i32 @f4(i32 %a0, i32 %a1) {
  %r = call i32 @llvm.riscv.sm4ks.i32.i8(i32 %a0, i32 %a1, i8 2)
  ret i32 %r
}

define i64 @f5(i64 %a0, i64 %a1) {
  %r = call i64 @llvm.riscv.sm4ks.i64.i8(i64 %a0, i64 %a1, i8 2)
  ret i64 %r
}

define i64 @f6(i64 %a0, i64 %a1) {
  %r = call i64 @llvm.riscv.sm4ks.i64.i32(i64 %a0, i64 %a1, i32 3)
  ret i64 %r
}

define i32 @f7(i32 %a0, i32 %a1) {
  %r = call i32 @llvm.riscv.sm4ed.i32.i8(i32 %a0, i32 %a1, i8 2)
  ret i32 %r
}

define i64 @f8(i64 %a0, i64 %a1) {
  %r = call i64 @llvm.riscv.sm4ed.i64.i8(i64 %a0, i64 %a1, i8 2)
  ret i64 %r
}

define i64 @f9(i64 %a0, i64 %a1) {
  %r = call i64 @llvm.riscv.sm4ed.i64.i32(i64 %a0, i64 %a1, i32 3)
  ret i64 %r
}

define i64 @f10(i64 %a0) {
  %r = call i64 @llvm.riscv.sha256sig0.i64(i64 %a0)
  ret i64 %r
}

define i64 @f11(i64 %a0) {
  %r = call i64 @llvm.riscv.sha256sig1.i64(i64 %a0)
  ret i64 %r
}

define i64 @f12(i64 %a0) {
  %r = call i64 @llvm.riscv.sha256sum0.i64(i64 %a0)
  ret i64 %r
}

define i64 @f13(i64 %a0) {
  %r = call i64 @llvm.riscv.sha256sum1.i64(i64 %a0)
  ret i64 %r
}

define i64 @f14(i64 %a0) {
  %r = call i64 @llvm.riscv.sm3p0.i64(i64 %a0)
  ret i64 %r
}

define i64 @f15(i64 %a0) {
  %r = call i64 @llvm.riscv.sm3p1.i64(i64 %a0)
  ret i64 %r
}

declare i32 @llvm.riscv.aes32dsi(i32, i32, i8)
declare i32 @llvm.riscv.aes32dsmi(i32, i32, i8)
declare i32 @llvm.riscv.aes32esmi(i32, i32, i8)
declare i32 @llvm.riscv.sm4ks.i32.i8(i32, i32, i8)
declare i64 @llvm.riscv.sm4ks.i64.i32(i64, i64, i32)
declare i32 @llvm.riscv.sm4ed.i32.i8(i32, i32, i8)
declare i64 @llvm.riscv.sm4ed.i64.i32(i64, i64, i32)
declare i64 @llvm.riscv.sha256sig0.i64(i64)
declare i64 @llvm.riscv.sha256sum0.i64(i64)
declare i64 @llvm.riscv.sha256sum1.i64(i64)
declare i64 @llvm.riscv.sm3p1.i64(i64)
