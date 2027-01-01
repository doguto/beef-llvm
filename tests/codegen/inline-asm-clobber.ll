; Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
; under the Apache License v2.0 with LLVM Exceptions.
; See LICENSE for license information.
; SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
; An instruction that only says that it changes memory, and whose result is unused, must stay.
target triple = "x86_64-unknown-linux-gnu"

@format = private constant [4 x i8] c"%d\0A\00"

declare i32 @printf(ptr, ...)

define i32 @main() {
  %place = alloca i32
  store i32 1, ptr %place
  %unused = call i32 asm "movl $$7, ($1)\0Amovl $$1, $0", "=r,r,~{memory}"(ptr %place)
  %value = load i32, ptr %place
  %count = call i32 (ptr, ...) @printf(ptr @format, i32 %value)
  ret i32 0
}
