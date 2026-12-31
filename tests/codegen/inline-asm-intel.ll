; Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
; under the Apache License v2.0 with LLVM Exceptions.
; See LICENSE for license information.
; SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
; Inline assembly in Intel syntax, with the numbers of its assemblers.
target triple = "x86_64-unknown-linux-gnu"

@format = private constant [9 x i8] c"%ld %ld\0A\00"
@values = global [4 x i64] [i64 11, i64 22, i64 33, i64 44]

declare i32 @printf(ptr, ...)

define i64 @number(i32 %index) noinline {
  switch i32 %index, label %a [ i32 1, label %b i32 2, label %c i32 3, label %d i32 4, label %e i32 5, label %f ]
a:
  %a0 = call i64 asm inteldialect "mov $0, 10h + 0ffh", "=r"()
  ret i64 %a0
b:
  %a1 = call i64 asm inteldialect "mov $0, 101b", "=r"()
  ret i64 %a1
c:
  %a2 = call i64 asm inteldialect "mov $0, 17o or 1000y", "=r"()
  ret i64 %a2
d:
  %a3 = call i64 asm inteldialect "mov $0, 0x1f and 99d", "=r"()
  ret i64 %a3
e:
  %a4 = call i64 asm inteldialect "mov $0, 0Ah\0A\09add $0, 0b1h", "=r"()
  ret i64 %a4
f:
  %a5 = call i64 asm inteldialect "mov $0, 25t shl 2", "=r"()
  ret i64 %a5
}

define i64 @memory(ptr %p, i64 %i) noinline {
  %1 = call i64 asm inteldialect "mov $0, qword ptr [$1 + 8*$2]\0A\09add $0, $3", "=&r,r,r,*m"(ptr %p, i64 %i, ptr elementtype(i64) getelementptr (i64, ptr @values, i64 1))
  ret i64 %1
}

; The text has both variants.
define i64 @variants(i64 %x) noinline {
  %1 = call i64 asm "$(leaq 3($1), $0$|lea $0, [$1 + 3]$)", "=r,r"(i64 %x)
  %2 = call i64 asm inteldialect "$(leaq 5($1), $0$|lea $0, [$1 + 5]$)", "=r,r"(i64 %1)
  ret i64 %2
}

define i32 @main() {
  br label %loop
loop:
  %i = phi i32 [ 0, %0 ], [ %next, %loop ]
  %n = call i64 @number(i32 %i)
  %j = zext i32 %i to i64
  %k = and i64 %j, 3
  %m = call i64 @memory(ptr @values, i64 %k)
  %v = call i64 @variants(i64 %m)
  call i32 (ptr, ...) @printf(ptr @format, i64 %n, i64 %v)
  %next = add i32 %i, 1
  %done = icmp eq i32 %next, 6
  br i1 %done, label %end, label %loop
end:
  ret i32 0
}
