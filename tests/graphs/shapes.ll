; Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
; under the Apache License v2.0 with LLVM Exceptions.
; See LICENSE for license information.
; SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
; Switches of every shape, memory functions of many sizes, atomic and masked operations. It prints what they compute.
target triple = "x86_64-unknown-linux-gnu"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
@number = private constant [6 x i8] c"%lld \00"
@newline = private constant [2 x i8] c"\0A\00"
declare i32 @printf(ptr, ...)
@from = global [256 x i8] zeroinitializer, align 16
@to = global [256 x i8] zeroinitializer, align 16
@cell = global i64 0
define i32 @dense(i32 %x) noinline  {
entry:
  switch i32 %x, label %default [
    i32 0, label %b0
    i32 1, label %b1
    i32 2, label %b2
    i32 3, label %b3
    i32 4, label %b4
    i32 5, label %b5
    i32 6, label %b6
    i32 7, label %b7
    i32 8, label %b8
    i32 9, label %b0
    i32 10, label %b1
    i32 11, label %b2
    i32 12, label %b3
    i32 13, label %b4
    i32 14, label %b5
    i32 15, label %b6
    i32 16, label %b7
    i32 17, label %b8
    i32 18, label %b0
    i32 19, label %b1
  ]
default:
  br label %end
b0:
  br label %end
b1:
  br label %end
b2:
  br label %end
b3:
  br label %end
b4:
  br label %end
b5:
  br label %end
b6:
  br label %end
b7:
  br label %end
b8:
  br label %end
end:
  %r = phi i32 [ -1, %default ], [ 3, %b0 ], [ 10, %b1 ], [ 17, %b2 ], [ 24, %b3 ], [ 31, %b4 ], [ 38, %b5 ], [ 45, %b6 ], [ 52, %b7 ], [ 59, %b8 ]
  ret i32 %r
}
define i32 @bits(i32 %x) noinline  {
entry:
  switch i32 %x, label %default [
    i32 1, label %b0
    i32 3, label %b0
    i32 5, label %b0
    i32 30, label %b0
    i32 7, label %b1
    i32 9, label %b1
    i32 40, label %b1
    i32 50, label %b1
    i32 60, label %b1
  ]
default:
  br label %end
b0:
  br label %end
b1:
  br label %end
end:
  %r = phi i32 [ -1, %default ], [ 3, %b0 ], [ 10, %b1 ]
  ret i32 %r
}
define i32 @sparse(i64 %x) noinline  {
entry:
  switch i64 %x, label %default [
    i64 -5000, label %b0
    i64 -4000, label %b1
    i64 -1000, label %b2
    i64 4000, label %b3
    i64 11000, label %b4
    i64 20000, label %b5
    i64 31000, label %b6
    i64 44000, label %b7
    i64 59000, label %b8
    i64 76000, label %b9
    i64 95000, label %b10
    i64 116000, label %b11
  ]
default:
  br label %end
b0:
  br label %end
b1:
  br label %end
b2:
  br label %end
b3:
  br label %end
b4:
  br label %end
b5:
  br label %end
b6:
  br label %end
b7:
  br label %end
b8:
  br label %end
b9:
  br label %end
b10:
  br label %end
b11:
  br label %end
end:
  %r = phi i32 [ -1, %default ], [ 3, %b0 ], [ 10, %b1 ], [ 17, %b2 ], [ 24, %b3 ], [ 31, %b4 ], [ 38, %b5 ], [ 45, %b6 ], [ 52, %b7 ], [ 59, %b8 ], [ 66, %b9 ], [ 73, %b10 ], [ 80, %b11 ]
  ret i32 %r
}
define i32 @ranges(i16 %x) noinline  {
entry:
  switch i16 %x, label %default [
    i16 0, label %b0
    i16 1, label %b0
    i16 2, label %b0
    i16 3, label %b0
    i16 4, label %b0
    i16 5, label %b0
    i16 6, label %b0
    i16 7, label %b0
    i16 8, label %b0
    i16 9, label %b0
    i16 20, label %b1
    i16 21, label %b1
    i16 22, label %b1
    i16 23, label %b1
    i16 24, label %b1
    i16 25, label %b1
    i16 26, label %b1
    i16 27, label %b1
    i16 28, label %b1
    i16 29, label %b1
    i16 30, label %b1
    i16 31, label %b1
    i16 32, label %b1
    i16 33, label %b1
    i16 34, label %b1
    i16 35, label %b1
    i16 36, label %b1
    i16 37, label %b1
    i16 38, label %b1
    i16 39, label %b1
    i16 100, label %b2
    i16 101, label %b2
    i16 102, label %b2
    i16 103, label %b2
    i16 104, label %b2
    i16 105, label %b2
    i16 106, label %b2
    i16 107, label %b2
    i16 108, label %b2
    i16 109, label %b2
    i16 110, label %b2
    i16 111, label %b2
    i16 112, label %b2
    i16 113, label %b2
    i16 114, label %b2
    i16 115, label %b2
    i16 116, label %b2
    i16 117, label %b2
    i16 118, label %b2
    i16 119, label %b2
    i16 120, label %b2
    i16 121, label %b2
    i16 122, label %b2
    i16 123, label %b2
    i16 124, label %b2
    i16 125, label %b2
    i16 126, label %b2
    i16 127, label %b2
    i16 128, label %b2
    i16 129, label %b2
    i16 130, label %b2
    i16 131, label %b2
    i16 132, label %b2
    i16 133, label %b2
    i16 134, label %b2
    i16 135, label %b2
    i16 136, label %b2
    i16 137, label %b2
    i16 138, label %b2
    i16 139, label %b2
    i16 140, label %b2
    i16 141, label %b2
    i16 142, label %b2
    i16 143, label %b2
    i16 144, label %b2
    i16 145, label %b2
    i16 146, label %b2
    i16 147, label %b2
    i16 148, label %b2
    i16 149, label %b2
  ]
default:
  br label %end
b0:
  br label %end
b1:
  br label %end
b2:
  br label %end
end:
  %r = phi i32 [ -1, %default ], [ 3, %b0 ], [ 10, %b1 ], [ 17, %b2 ]
  ret i32 %r
}
define i32 @two(i8 %x) noinline  {
entry:
  switch i8 %x, label %default [
    i8 3, label %b0
    i8 -3, label %b1
  ]
default:
  br label %end
b0:
  br label %end
b1:
  br label %end
end:
  %r = phi i32 [ -1, %default ], [ 3, %b0 ], [ 10, %b1 ]
  ret i32 %r
}
define i32 @mixed(i32 %x) noinline  {
entry:
  switch i32 %x, label %default [
    i32 100, label %b0
    i32 101, label %b1
    i32 102, label %b2
    i32 103, label %b3
    i32 104, label %b4
    i32 105, label %b0
    i32 106, label %b1
    i32 107, label %b2
    i32 108, label %b3
    i32 109, label %b4
    i32 110, label %b0
    i32 111, label %b1
    i32 112, label %b2
    i32 113, label %b3
    i32 114, label %b4
    i32 115, label %b0
    i32 116, label %b1
    i32 117, label %b2
    i32 118, label %b3
    i32 119, label %b4
    i32 1000, label %b5
    i32 1002, label %b5
    i32 1005, label %b5
    i32 1009, label %b5
    i32 1012, label %b5
    i32 5, label %b6
    i32 70000, label %b7
    i32 -5, label %b8
  ]
default:
  br label %end
b0:
  br label %end
b1:
  br label %end
b2:
  br label %end
b3:
  br label %end
b4:
  br label %end
b5:
  br label %end
b6:
  br label %end
b7:
  br label %end
b8:
  br label %end
end:
  %r = phi i32 [ -1, %default ], [ 3, %b0 ], [ 10, %b1 ], [ 17, %b2 ], [ 24, %b3 ], [ 31, %b4 ], [ 38, %b5 ], [ 45, %b6 ], [ 52, %b7 ], [ 59, %b8 ]
  ret i32 %r
}
!0 = !{!"branch_weights", i32 1, i32 2, i32 3, i32 100, i32 5, i32 6, i32 1000, i32 8}
define i32 @weights(i32 %x) noinline  {
entry:
  switch i32 %x, label %default [
    i32 0, label %b0
    i32 3, label %b1
    i32 6, label %b2
    i32 9, label %b3
    i32 12, label %b4
    i32 15, label %b5
    i32 18, label %b6
  ], !prof !0
default:
  br label %end
b0:
  br label %end
b1:
  br label %end
b2:
  br label %end
b3:
  br label %end
b4:
  br label %end
b5:
  br label %end
b6:
  br label %end
end:
  %r = phi i32 [ -1, %default ], [ 3, %b0 ], [ 10, %b1 ], [ 17, %b2 ], [ 24, %b3 ], [ 31, %b4 ], [ 38, %b5 ], [ 45, %b6 ]
  ret i32 %r
}
define i32 @size(i32 %x) noinline optsize {
entry:
  switch i32 %x, label %default [
    i32 0, label %b0
    i32 1, label %b1
    i32 2, label %b2
    i32 3, label %b3
    i32 4, label %b0
    i32 5, label %b1
    i32 6, label %b2
    i32 7, label %b3
    i32 8, label %b0
    i32 9, label %b1
    i32 10, label %b2
    i32 11, label %b3
  ]
default:
  br label %end
b0:
  br label %end
b1:
  br label %end
b2:
  br label %end
b3:
  br label %end
end:
  %r = phi i32 [ -1, %default ], [ 3, %b0 ], [ 10, %b1 ], [ 17, %b2 ], [ 24, %b3 ]
  ret i32 %r
}
define i32 @wide(i128 %x) noinline  {
entry:
  switch i128 %x, label %default [
    i128 1180591620717411303424, label %b0
    i128 1180591620717411303425, label %b1
    i128 1180591620717411303426, label %b0
    i128 1180591620717411303427, label %b1
    i128 1180591620717411303428, label %b0
    i128 5, label %b2
  ]
default:
  br label %end
b0:
  br label %end
b1:
  br label %end
b2:
  br label %end
end:
  %r = phi i32 [ -1, %default ], [ 3, %b0 ], [ 10, %b1 ], [ 17, %b2 ]
  ret i32 %r
}
define i32 @all(i2 %x) noinline  {
entry:
  switch i2 %x, label %default [
    i2 0, label %b0
    i2 1, label %b1
    i2 -2, label %b2
    i2 -1, label %b3
  ]
default:
  br label %end
b0:
  br label %end
b1:
  br label %end
b2:
  br label %end
b3:
  br label %end
end:
  %r = phi i32 [ -1, %default ], [ 3, %b0 ], [ 10, %b1 ], [ 17, %b2 ], [ 24, %b3 ]
  ret i32 %r
}
define i64 @sum(ptr %p) noinline {
entry:
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %next, %loop ]
  %s = phi i64 [ 7, %entry ], [ %t, %loop ]
  %a = getelementptr i8, ptr %p, i64 %i
  %b = load i8, ptr %a
  %z = zext i8 %b to i64
  %m = mul i64 %s, 31
  %t = add i64 %m, %z
  %next = add i64 %i, 1
  %done = icmp eq i64 %next, 256
  br i1 %done, label %end, label %loop
end:
  ret i64 %t
}
define void @fill() noinline {
entry:
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %next, %loop ]
  %a = getelementptr [256 x i8], ptr @from, i64 0, i64 %i
  %m = mul i64 %i, 73
  %v = trunc i64 %m to i8
  store i8 %v, ptr %a
  %b = getelementptr [256 x i8], ptr @to, i64 0, i64 %i
  store i8 -1, ptr %b
  %next = add i64 %i, 1
  %done = icmp eq i64 %next, 256
  br i1 %done, label %end, label %loop
end:
  ret void
}
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
declare void @llvm.memcpy.inline.p0.p0.i64(ptr, ptr, i64, i1)
define void @copy0(ptr %d, ptr %s, i8 %v) noinline  {
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %d, ptr align 16 %s, i64 0, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 0, i1 false)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr align 16 %d2, i8 %v, i64 0, i1 false)
  ret void
}
define void @copy1(ptr %d, ptr %s, i8 %v) noinline minsize {
  call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s, i64 1, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 1, i1 true)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr %d2, i8 -1, i64 0, i1 false)
  ret void
}
define void @copy2(ptr %d, ptr %s, i8 %v) noinline  {
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %d, ptr align 4 %s, i64 2, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 2, i1 true)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr align 4 %d2, i8 %v, i64 1, i1 false)
  ret void
}
define void @copy3(ptr %d, ptr %s, i8 %v) noinline optsize {
  call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s, i64 3, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 3, i1 false)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr %d2, i8 %v, i64 1, i1 false)
  ret void
}
define void @copy4(ptr %d, ptr %s, i8 %v) noinline  {
  call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s, i64 4, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 4, i1 false)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr %d2, i8 %v, i64 2, i1 false)
  ret void
}
define void @copy5(ptr %d, ptr %s, i8 %v) noinline  {
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %d, ptr align 4 %s, i64 5, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 5, i1 true)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr align 4 %d2, i8 %v, i64 2, i1 false)
  ret void
}
define void @copy7(ptr %d, ptr %s, i8 %v) noinline minsize {
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %d, ptr align 4 %s, i64 7, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 7, i1 false)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr align 4 %d2, i8 %v, i64 3, i1 false)
  ret void
}
define void @copy8(ptr %d, ptr %s, i8 %v) noinline  {
  call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s, i64 8, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 8, i1 true)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr %d2, i8 -1, i64 4, i1 false)
  ret void
}
define void @copy9(ptr %d, ptr %s, i8 %v) noinline  {
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %d, ptr align 16 %s, i64 9, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 9, i1 true)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr align 16 %d2, i8 -1, i64 4, i1 false)
  ret void
}
define void @copy12(ptr %d, ptr %s, i8 %v) noinline minsize {
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %d, ptr align 4 %s, i64 12, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 12, i1 true)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr align 4 %d2, i8 %v, i64 6, i1 false)
  ret void
}
define void @copy15(ptr %d, ptr %s, i8 %v) noinline minsize {
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %d, ptr align 4 %s, i64 15, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 15, i1 true)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr align 4 %d2, i8 -1, i64 7, i1 false)
  ret void
}
define void @copy16(ptr %d, ptr %s, i8 %v) noinline minsize {
  call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s, i64 16, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 16, i1 true)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr %d2, i8 %v, i64 8, i1 false)
  ret void
}
define void @copy17(ptr %d, ptr %s, i8 %v) noinline  {
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %d, ptr align 4 %s, i64 17, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 17, i1 false)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr align 4 %d2, i8 17, i64 8, i1 false)
  ret void
}
define void @copy24(ptr %d, ptr %s, i8 %v) noinline optsize {
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %d, ptr align 16 %s, i64 24, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 24, i1 false)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr align 16 %d2, i8 -1, i64 12, i1 false)
  ret void
}
define void @copy31(ptr %d, ptr %s, i8 %v) noinline  {
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %d, ptr align 16 %s, i64 31, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 31, i1 true)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr align 16 %d2, i8 0, i64 15, i1 false)
  ret void
}
define void @copy32(ptr %d, ptr %s, i8 %v) noinline minsize {
  call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s, i64 32, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 32, i1 false)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr %d2, i8 17, i64 16, i1 false)
  ret void
}
define void @copy33(ptr %d, ptr %s, i8 %v) noinline minsize {
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %d, ptr align 16 %s, i64 33, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 33, i1 false)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr align 16 %d2, i8 -1, i64 16, i1 false)
  ret void
}
define void @copy48(ptr %d, ptr %s, i8 %v) noinline  {
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %d, ptr align 4 %s, i64 48, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 48, i1 true)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr align 4 %d2, i8 17, i64 24, i1 false)
  ret void
}
define void @copy63(ptr %d, ptr %s, i8 %v) noinline optsize {
  call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s, i64 63, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 63, i1 true)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr %d2, i8 17, i64 31, i1 false)
  ret void
}
define void @copy64(ptr %d, ptr %s, i8 %v) noinline  {
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %d, ptr align 16 %s, i64 64, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 64, i1 true)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr align 16 %d2, i8 -1, i64 32, i1 false)
  ret void
}
define void @copy65(ptr %d, ptr %s, i8 %v) noinline minsize {
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %d, ptr align 16 %s, i64 65, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 65, i1 false)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr align 16 %d2, i8 17, i64 32, i1 false)
  ret void
}
define void @copy100(ptr %d, ptr %s, i8 %v) noinline optsize {
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %d, ptr align 4 %s, i64 100, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 100, i1 true)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr align 4 %d2, i8 %v, i64 50, i1 false)
  ret void
}
define void @copy127(ptr %d, ptr %s, i8 %v) noinline optsize {
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %d, ptr align 16 %s, i64 127, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 120, i1 true)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr align 16 %d2, i8 %v, i64 63, i1 false)
  ret void
}
define void @copy128(ptr %d, ptr %s, i8 %v) noinline minsize {
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %d, ptr align 4 %s, i64 128, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 120, i1 false)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr align 4 %d2, i8 17, i64 64, i1 false)
  ret void
}
define void @copy129(ptr %d, ptr %s, i8 %v) noinline minsize {
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %d, ptr align 16 %s, i64 129, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 120, i1 false)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr align 16 %d2, i8 -1, i64 64, i1 false)
  ret void
}
define void @copy200(ptr %d, ptr %s, i8 %v) noinline optsize {
  call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s, i64 200, i1 false)
  %d1 = getelementptr i8, ptr %d, i64 48
  %s1 = getelementptr i8, ptr %d, i64 45
  call void @llvm.memmove.p0.p0.i64(ptr %d1, ptr %s1, i64 120, i1 false)
  %d2 = getelementptr i8, ptr %d, i64 16
  call void @llvm.memset.p0.i64(ptr %d2, i8 0, i64 100, i1 false)
  ret void
}
define i8 @atomic8(ptr %p, i8 %v) noinline {
  %r0 = load atomic i8, ptr %p seq_cst, align 1
  %o0 = atomicrmw add ptr %p, i8 %v seq_cst
  %x0 = mul i8 %r0, 13
  %r1 = xor i8 %x0, %o0
  %o1 = atomicrmw sub ptr %p, i8 %v monotonic
  %x1 = mul i8 %r1, 13
  %r2 = xor i8 %x1, %o1
  %o2 = atomicrmw and ptr %p, i8 %v acquire
  %x2 = mul i8 %r2, 13
  %r3 = xor i8 %x2, %o2
  %o3 = atomicrmw or ptr %p, i8 %v monotonic
  %x3 = mul i8 %r3, 13
  %r4 = xor i8 %x3, %o3
  %o4 = atomicrmw xor ptr %p, i8 %v monotonic
  %x4 = mul i8 %r4, 13
  %r5 = xor i8 %x4, %o4
  %o5 = atomicrmw xchg ptr %p, i8 %v acquire
  %x5 = mul i8 %r5, 13
  %r6 = xor i8 %x5, %o5
  %o6 = atomicrmw nand ptr %p, i8 %v monotonic
  %x6 = mul i8 %r6, 13
  %r7 = xor i8 %x6, %o6
  %o7 = atomicrmw max ptr %p, i8 %v seq_cst
  %x7 = mul i8 %r7, 13
  %r8 = xor i8 %x7, %o7
  %o8 = atomicrmw min ptr %p, i8 %v monotonic
  %x8 = mul i8 %r8, 13
  %r9 = xor i8 %x8, %o8
  %o9 = atomicrmw umax ptr %p, i8 %v acquire
  %x9 = mul i8 %r9, 13
  %r10 = xor i8 %x9, %o9
  %o10 = atomicrmw umin ptr %p, i8 %v acquire
  %x10 = mul i8 %r10, 13
  %r11 = xor i8 %x10, %o10
  %c = cmpxchg ptr %p, i8 %v, i8 99 seq_cst monotonic
  %c0 = extractvalue { i8, i1 } %c, 0
  %c1 = extractvalue { i8, i1 } %c, 1
  %e = zext i1 %c1 to i8
  %q = add i8 %c0, %e
  %l = load atomic i8, ptr %p acquire, align 1
  store atomic i8 77, ptr %p release, align 1
  fence seq_cst
  %s = xor i8 %l, %r11
  %t = add i8 %s, %q
  ret i8 %t
}
define i16 @atomic16(ptr %p, i16 %v) noinline {
  %r0 = load atomic i16, ptr %p seq_cst, align 2
  %o0 = atomicrmw add ptr %p, i16 %v acquire
  %x0 = mul i16 %r0, 13
  %r1 = xor i16 %x0, %o0
  %o1 = atomicrmw sub ptr %p, i16 %v monotonic
  %x1 = mul i16 %r1, 13
  %r2 = xor i16 %x1, %o1
  %o2 = atomicrmw and ptr %p, i16 %v monotonic
  %x2 = mul i16 %r2, 13
  %r3 = xor i16 %x2, %o2
  %o3 = atomicrmw or ptr %p, i16 %v acquire
  %x3 = mul i16 %r3, 13
  %r4 = xor i16 %x3, %o3
  %o4 = atomicrmw xor ptr %p, i16 %v acquire
  %x4 = mul i16 %r4, 13
  %r5 = xor i16 %x4, %o4
  %o5 = atomicrmw xchg ptr %p, i16 %v seq_cst
  %x5 = mul i16 %r5, 13
  %r6 = xor i16 %x5, %o5
  %o6 = atomicrmw nand ptr %p, i16 %v acquire
  %x6 = mul i16 %r6, 13
  %r7 = xor i16 %x6, %o6
  %o7 = atomicrmw max ptr %p, i16 %v monotonic
  %x7 = mul i16 %r7, 13
  %r8 = xor i16 %x7, %o7
  %o8 = atomicrmw min ptr %p, i16 %v acquire
  %x8 = mul i16 %r8, 13
  %r9 = xor i16 %x8, %o8
  %o9 = atomicrmw umax ptr %p, i16 %v seq_cst
  %x9 = mul i16 %r9, 13
  %r10 = xor i16 %x9, %o9
  %o10 = atomicrmw umin ptr %p, i16 %v acquire
  %x10 = mul i16 %r10, 13
  %r11 = xor i16 %x10, %o10
  %c = cmpxchg ptr %p, i16 %v, i16 99 seq_cst monotonic
  %c0 = extractvalue { i16, i1 } %c, 0
  %c1 = extractvalue { i16, i1 } %c, 1
  %e = zext i1 %c1 to i16
  %q = add i16 %c0, %e
  %l = load atomic i16, ptr %p acquire, align 2
  store atomic i16 77, ptr %p release, align 2
  fence seq_cst
  %s = xor i16 %l, %r11
  %t = add i16 %s, %q
  ret i16 %t
}
define i32 @atomic32(ptr %p, i32 %v) noinline {
  %r0 = load atomic i32, ptr %p seq_cst, align 4
  %o0 = atomicrmw add ptr %p, i32 %v seq_cst
  %x0 = mul i32 %r0, 13
  %r1 = xor i32 %x0, %o0
  %o1 = atomicrmw sub ptr %p, i32 %v acquire
  %x1 = mul i32 %r1, 13
  %r2 = xor i32 %x1, %o1
  %o2 = atomicrmw and ptr %p, i32 %v acquire
  %x2 = mul i32 %r2, 13
  %r3 = xor i32 %x2, %o2
  %o3 = atomicrmw or ptr %p, i32 %v seq_cst
  %x3 = mul i32 %r3, 13
  %r4 = xor i32 %x3, %o3
  %o4 = atomicrmw xor ptr %p, i32 %v acquire
  %x4 = mul i32 %r4, 13
  %r5 = xor i32 %x4, %o4
  %o5 = atomicrmw xchg ptr %p, i32 %v monotonic
  %x5 = mul i32 %r5, 13
  %r6 = xor i32 %x5, %o5
  %o6 = atomicrmw nand ptr %p, i32 %v monotonic
  %x6 = mul i32 %r6, 13
  %r7 = xor i32 %x6, %o6
  %o7 = atomicrmw max ptr %p, i32 %v monotonic
  %x7 = mul i32 %r7, 13
  %r8 = xor i32 %x7, %o7
  %o8 = atomicrmw min ptr %p, i32 %v monotonic
  %x8 = mul i32 %r8, 13
  %r9 = xor i32 %x8, %o8
  %o9 = atomicrmw umax ptr %p, i32 %v monotonic
  %x9 = mul i32 %r9, 13
  %r10 = xor i32 %x9, %o9
  %o10 = atomicrmw umin ptr %p, i32 %v monotonic
  %x10 = mul i32 %r10, 13
  %r11 = xor i32 %x10, %o10
  %c = cmpxchg ptr %p, i32 %v, i32 99 seq_cst monotonic
  %c0 = extractvalue { i32, i1 } %c, 0
  %c1 = extractvalue { i32, i1 } %c, 1
  %e = zext i1 %c1 to i32
  %q = add i32 %c0, %e
  %l = load atomic i32, ptr %p acquire, align 4
  store atomic i32 77, ptr %p release, align 4
  fence seq_cst
  %s = xor i32 %l, %r11
  %t = add i32 %s, %q
  ret i32 %t
}
define i64 @atomic64(ptr %p, i64 %v) noinline {
  %r0 = load atomic i64, ptr %p seq_cst, align 8
  %o0 = atomicrmw add ptr %p, i64 %v seq_cst
  %x0 = mul i64 %r0, 13
  %r1 = xor i64 %x0, %o0
  %o1 = atomicrmw sub ptr %p, i64 %v monotonic
  %x1 = mul i64 %r1, 13
  %r2 = xor i64 %x1, %o1
  %o2 = atomicrmw and ptr %p, i64 %v monotonic
  %x2 = mul i64 %r2, 13
  %r3 = xor i64 %x2, %o2
  %o3 = atomicrmw or ptr %p, i64 %v acquire
  %x3 = mul i64 %r3, 13
  %r4 = xor i64 %x3, %o3
  %o4 = atomicrmw xor ptr %p, i64 %v seq_cst
  %x4 = mul i64 %r4, 13
  %r5 = xor i64 %x4, %o4
  %o5 = atomicrmw xchg ptr %p, i64 %v monotonic
  %x5 = mul i64 %r5, 13
  %r6 = xor i64 %x5, %o5
  %o6 = atomicrmw nand ptr %p, i64 %v acquire
  %x6 = mul i64 %r6, 13
  %r7 = xor i64 %x6, %o6
  %o7 = atomicrmw max ptr %p, i64 %v acquire
  %x7 = mul i64 %r7, 13
  %r8 = xor i64 %x7, %o7
  %o8 = atomicrmw min ptr %p, i64 %v monotonic
  %x8 = mul i64 %r8, 13
  %r9 = xor i64 %x8, %o8
  %o9 = atomicrmw umax ptr %p, i64 %v monotonic
  %x9 = mul i64 %r9, 13
  %r10 = xor i64 %x9, %o9
  %o10 = atomicrmw umin ptr %p, i64 %v acquire
  %x10 = mul i64 %r10, 13
  %r11 = xor i64 %x10, %o10
  %c = cmpxchg ptr %p, i64 %v, i64 99 seq_cst monotonic
  %c0 = extractvalue { i64, i1 } %c, 0
  %c1 = extractvalue { i64, i1 } %c, 1
  %e = zext i1 %c1 to i64
  %q = add i64 %c0, %e
  %l = load atomic i64, ptr %p acquire, align 8
  store atomic i64 77, ptr %p release, align 8
  fence seq_cst
  %s = xor i64 %l, %r11
  %t = add i64 %s, %q
  ret i64 %t
}
declare <4 x i32> @llvm.masked.load.v4i32.p0(ptr, i32, <4 x i1>, <4 x i32>)
declare void @llvm.masked.store.v4i32.p0(<4 x i32>, ptr, i32, <4 x i1>)
declare i32 @llvm.vector.reduce.add.v4i32(<4 x i32>)
define i32 @masked(ptr %p, <4 x i32> %k) noinline "target-features"="+avx2" {
  %m = icmp sgt <4 x i32> %k, <i32 1, i32 1, i32 1, i32 1>
  %v = call <4 x i32> @llvm.masked.load.v4i32.p0(ptr %p, i32 4, <4 x i1> %m, <4 x i32> %k)
  %q = getelementptr i8, ptr %p, i64 16
  %n = xor <4 x i1> %m, <i1 true, i1 true, i1 true, i1 true>
  call void @llvm.masked.store.v4i32.p0(<4 x i32> %v, ptr %q, i32 4, <4 x i1> %n)
  %w = load <4 x i32>, ptr %q
  %x = mul <4 x i32> %v, %w
  %r = call i32 @llvm.vector.reduce.add.v4i32(<4 x i32> %x)
  ret i32 %r
}
declare i32 @llvm.sdiv.fix.i32(i32, i32, i32)
declare i32 @llvm.smul.fix.i32(i32, i32, i32)
declare i32 @llvm.umul.fix.sat.i32(i32, i32, i32)
declare i32 @llvm.sshl.sat.i32(i32, i32)
declare i32 @llvm.is.constant.i32(i32)
define i32 @fixed(i32 %a, i32 %b) noinline {
  %m = call i32 @llvm.smul.fix.i32(i32 %a, i32 %b, i32 8)
  %s = call i32 @llvm.sshl.sat.i32(i32 %a, i32 20)
  %r = xor i32 %m, %s
  ret i32 %r
}
define { i64, i32, double } @triple(i64 %a, { i32, [2 x i16] } %s) noinline {
  %x = extractvalue { i32, [2 x i16] } %s, 1, 1
  %y = sext i16 %x to i32
  %d = sitofp i64 %a to double
  %1 = insertvalue { i64, i32, double } undef, i64 %a, 0
  %2 = insertvalue { i64, i32, double } %1, i32 %y, 1
  %3 = insertvalue { i64, i32, double } %2, double %d, 2
  ret { i64, i32, double } %3
}
define i32 @conditions(i32 %a, i32 %b, i32 %c, double %d) noinline {
entry:
  %1 = icmp slt i32 %a, %b
  %2 = icmp ult i32 %b, %c
  %3 = fcmp ogt double %d, 1.0
  %4 = and i1 %1, %2
  %5 = or i1 %4, %3
  br i1 %5, label %yes, label %no
yes:
  %6 = select i1 %1, i1 %3, i1 false
  %7 = select i1 %6, i1 true, i1 %2
  br i1 %7, label %more, label %no
more:
  %8 = icmp eq i32 %a, 0
  %9 = icmp eq i32 %b, 0
  %10 = and i1 %8, %9
  %11 = xor i1 %10, true
  br i1 %11, label %end, label %no
no:
  br label %end
end:
  %r = phi i32 [ 1, %more ], [ 2, %no ]
  ret i32 %r
}
define i32 @main() {
  %c0 = call i32 @dense(i32 -2)
  %e1 = sext i32 %c0 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e1)
  %c3 = call i32 @dense(i32 -1)
  %e2 = sext i32 %c3 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e2)
  %c6 = call i32 @dense(i32 0)
  %e3 = sext i32 %c6 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e3)
  %c9 = call i32 @dense(i32 1)
  %e4 = sext i32 %c9 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e4)
  %c12 = call i32 @dense(i32 2)
  %e5 = sext i32 %c12 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e5)
  %c15 = call i32 @dense(i32 3)
  %e6 = sext i32 %c15 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e6)
  %c18 = call i32 @dense(i32 4)
  %e7 = sext i32 %c18 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e7)
  %c21 = call i32 @dense(i32 5)
  %e8 = sext i32 %c21 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e8)
  %c24 = call i32 @dense(i32 6)
  %e9 = sext i32 %c24 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e9)
  %c27 = call i32 @dense(i32 7)
  %e10 = sext i32 %c27 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e10)
  %c30 = call i32 @dense(i32 8)
  %e11 = sext i32 %c30 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e11)
  %c33 = call i32 @dense(i32 9)
  %e12 = sext i32 %c33 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e12)
  %c36 = call i32 @dense(i32 10)
  %e13 = sext i32 %c36 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e13)
  %c39 = call i32 @dense(i32 11)
  %e14 = sext i32 %c39 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e14)
  %c42 = call i32 @dense(i32 12)
  %e15 = sext i32 %c42 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e15)
  %c45 = call i32 @dense(i32 13)
  %e16 = sext i32 %c45 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e16)
  %c48 = call i32 @dense(i32 14)
  %e17 = sext i32 %c48 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e17)
  %c51 = call i32 @dense(i32 15)
  %e18 = sext i32 %c51 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e18)
  %c54 = call i32 @dense(i32 16)
  %e19 = sext i32 %c54 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e19)
  %c57 = call i32 @dense(i32 17)
  %e20 = sext i32 %c57 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e20)
  %c60 = call i32 @dense(i32 18)
  %e21 = sext i32 %c60 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e21)
  %c63 = call i32 @dense(i32 19)
  %e22 = sext i32 %c63 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e22)
  %c66 = call i32 @dense(i32 20)
  %e23 = sext i32 %c66 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e23)
  %c69 = call i32 @dense(i32 21)
  %e24 = sext i32 %c69 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e24)
  %c72 = call i32 @dense(i32 22)
  %e25 = sext i32 %c72 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e25)
  call i32 (ptr, ...) @printf(ptr @newline)
  %c76 = call i32 @bits(i32 0)
  %e26 = sext i32 %c76 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e26)
  %c79 = call i32 @bits(i32 1)
  %e27 = sext i32 %c79 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e27)
  %c82 = call i32 @bits(i32 2)
  %e28 = sext i32 %c82 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e28)
  %c85 = call i32 @bits(i32 3)
  %e29 = sext i32 %c85 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e29)
  %c88 = call i32 @bits(i32 5)
  %e30 = sext i32 %c88 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e30)
  %c91 = call i32 @bits(i32 7)
  %e31 = sext i32 %c91 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e31)
  %c94 = call i32 @bits(i32 8)
  %e32 = sext i32 %c94 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e32)
  %c97 = call i32 @bits(i32 9)
  %e33 = sext i32 %c97 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e33)
  %c100 = call i32 @bits(i32 30)
  %e34 = sext i32 %c100 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e34)
  %c103 = call i32 @bits(i32 31)
  %e35 = sext i32 %c103 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e35)
  %c106 = call i32 @bits(i32 40)
  %e36 = sext i32 %c106 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e36)
  %c109 = call i32 @bits(i32 50)
  %e37 = sext i32 %c109 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e37)
  %c112 = call i32 @bits(i32 60)
  %e38 = sext i32 %c112 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e38)
  %c115 = call i32 @bits(i32 61)
  %e39 = sext i32 %c115 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e39)
  %c118 = call i32 @bits(i32 63)
  %e40 = sext i32 %c118 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e40)
  %c121 = call i32 @bits(i32 64)
  %e41 = sext i32 %c121 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e41)
  %c124 = call i32 @bits(i32 200)
  %e42 = sext i32 %c124 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e42)
  %c127 = call i32 @bits(i32 -1)
  %e43 = sext i32 %c127 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e43)
  call i32 (ptr, ...) @printf(ptr @newline)
  %c131 = call i32 @sparse(i64 -5000)
  %e44 = sext i32 %c131 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e44)
  %c134 = call i32 @sparse(i64 -4000)
  %e45 = sext i32 %c134 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e45)
  %c137 = call i32 @sparse(i64 -1000)
  %e46 = sext i32 %c137 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e46)
  %c140 = call i32 @sparse(i64 4000)
  %e47 = sext i32 %c140 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e47)
  %c143 = call i32 @sparse(i64 11000)
  %e48 = sext i32 %c143 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e48)
  %c146 = call i32 @sparse(i64 20000)
  %e49 = sext i32 %c146 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e49)
  %c149 = call i32 @sparse(i64 31000)
  %e50 = sext i32 %c149 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e50)
  %c152 = call i32 @sparse(i64 44000)
  %e51 = sext i32 %c152 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e51)
  %c155 = call i32 @sparse(i64 59000)
  %e52 = sext i32 %c155 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e52)
  %c158 = call i32 @sparse(i64 76000)
  %e53 = sext i32 %c158 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e53)
  %c161 = call i32 @sparse(i64 95000)
  %e54 = sext i32 %c161 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e54)
  %c164 = call i32 @sparse(i64 116000)
  %e55 = sext i32 %c164 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e55)
  %c167 = call i32 @sparse(i64 0)
  %e56 = sext i32 %c167 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e56)
  %c170 = call i32 @sparse(i64 1)
  %e57 = sext i32 %c170 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e57)
  %c173 = call i32 @sparse(i64 -1)
  %e58 = sext i32 %c173 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e58)
  call i32 (ptr, ...) @printf(ptr @newline)
  %c177 = call i32 @ranges(i16 -1)
  %e59 = sext i32 %c177 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e59)
  %c180 = call i32 @ranges(i16 0)
  %e60 = sext i32 %c180 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e60)
  %c183 = call i32 @ranges(i16 9)
  %e61 = sext i32 %c183 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e61)
  %c186 = call i32 @ranges(i16 10)
  %e62 = sext i32 %c186 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e62)
  %c189 = call i32 @ranges(i16 19)
  %e63 = sext i32 %c189 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e63)
  %c192 = call i32 @ranges(i16 20)
  %e64 = sext i32 %c192 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e64)
  %c195 = call i32 @ranges(i16 39)
  %e65 = sext i32 %c195 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e65)
  %c198 = call i32 @ranges(i16 40)
  %e66 = sext i32 %c198 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e66)
  %c201 = call i32 @ranges(i16 99)
  %e67 = sext i32 %c201 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e67)
  %c204 = call i32 @ranges(i16 100)
  %e68 = sext i32 %c204 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e68)
  %c207 = call i32 @ranges(i16 149)
  %e69 = sext i32 %c207 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e69)
  %c210 = call i32 @ranges(i16 150)
  %e70 = sext i32 %c210 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e70)
  %c213 = call i32 @ranges(i16 -32768)
  %e71 = sext i32 %c213 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e71)
  %c216 = call i32 @ranges(i16 32767)
  %e72 = sext i32 %c216 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e72)
  call i32 (ptr, ...) @printf(ptr @newline)
  %c220 = call i32 @two(i8 3)
  %e73 = sext i32 %c220 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e73)
  %c223 = call i32 @two(i8 -3)
  %e74 = sext i32 %c223 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e74)
  %c226 = call i32 @two(i8 0)
  %e75 = sext i32 %c226 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e75)
  %c229 = call i32 @two(i8 127)
  %e76 = sext i32 %c229 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e76)
  call i32 (ptr, ...) @printf(ptr @newline)
  %c233 = call i32 @mixed(i32 99)
  %e77 = sext i32 %c233 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e77)
  %c236 = call i32 @mixed(i32 100)
  %e78 = sext i32 %c236 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e78)
  %c239 = call i32 @mixed(i32 107)
  %e79 = sext i32 %c239 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e79)
  %c242 = call i32 @mixed(i32 119)
  %e80 = sext i32 %c242 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e80)
  %c245 = call i32 @mixed(i32 120)
  %e81 = sext i32 %c245 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e81)
  %c248 = call i32 @mixed(i32 1000)
  %e82 = sext i32 %c248 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e82)
  %c251 = call i32 @mixed(i32 1001)
  %e83 = sext i32 %c251 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e83)
  %c254 = call i32 @mixed(i32 1002)
  %e84 = sext i32 %c254 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e84)
  %c257 = call i32 @mixed(i32 1005)
  %e85 = sext i32 %c257 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e85)
  %c260 = call i32 @mixed(i32 1009)
  %e86 = sext i32 %c260 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e86)
  %c263 = call i32 @mixed(i32 1012)
  %e87 = sext i32 %c263 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e87)
  %c266 = call i32 @mixed(i32 1013)
  %e88 = sext i32 %c266 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e88)
  %c269 = call i32 @mixed(i32 5)
  %e89 = sext i32 %c269 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e89)
  %c272 = call i32 @mixed(i32 70000)
  %e90 = sext i32 %c272 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e90)
  %c275 = call i32 @mixed(i32 -5)
  %e91 = sext i32 %c275 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e91)
  %c278 = call i32 @mixed(i32 0)
  %e92 = sext i32 %c278 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e92)
  call i32 (ptr, ...) @printf(ptr @newline)
  %c282 = call i32 @weights(i32 0)
  %e93 = sext i32 %c282 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e93)
  %c285 = call i32 @weights(i32 3)
  %e94 = sext i32 %c285 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e94)
  %c288 = call i32 @weights(i32 6)
  %e95 = sext i32 %c288 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e95)
  %c291 = call i32 @weights(i32 9)
  %e96 = sext i32 %c291 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e96)
  %c294 = call i32 @weights(i32 12)
  %e97 = sext i32 %c294 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e97)
  %c297 = call i32 @weights(i32 15)
  %e98 = sext i32 %c297 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e98)
  %c300 = call i32 @weights(i32 18)
  %e99 = sext i32 %c300 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e99)
  %c303 = call i32 @weights(i32 1)
  %e100 = sext i32 %c303 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e100)
  %c306 = call i32 @weights(i32 21)
  %e101 = sext i32 %c306 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e101)
  call i32 (ptr, ...) @printf(ptr @newline)
  %c310 = call i32 @size(i32 -1)
  %e102 = sext i32 %c310 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e102)
  %c313 = call i32 @size(i32 0)
  %e103 = sext i32 %c313 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e103)
  %c316 = call i32 @size(i32 1)
  %e104 = sext i32 %c316 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e104)
  %c319 = call i32 @size(i32 2)
  %e105 = sext i32 %c319 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e105)
  %c322 = call i32 @size(i32 3)
  %e106 = sext i32 %c322 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e106)
  %c325 = call i32 @size(i32 4)
  %e107 = sext i32 %c325 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e107)
  %c328 = call i32 @size(i32 5)
  %e108 = sext i32 %c328 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e108)
  %c331 = call i32 @size(i32 6)
  %e109 = sext i32 %c331 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e109)
  %c334 = call i32 @size(i32 7)
  %e110 = sext i32 %c334 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e110)
  %c337 = call i32 @size(i32 8)
  %e111 = sext i32 %c337 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e111)
  %c340 = call i32 @size(i32 9)
  %e112 = sext i32 %c340 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e112)
  %c343 = call i32 @size(i32 10)
  %e113 = sext i32 %c343 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e113)
  %c346 = call i32 @size(i32 11)
  %e114 = sext i32 %c346 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e114)
  %c349 = call i32 @size(i32 12)
  %e115 = sext i32 %c349 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e115)
  call i32 (ptr, ...) @printf(ptr @newline)
  %c353 = call i32 @wide(i128 1180591620717411303424)
  %e116 = sext i32 %c353 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e116)
  %c356 = call i32 @wide(i128 1180591620717411303425)
  %e117 = sext i32 %c356 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e117)
  %c359 = call i32 @wide(i128 1180591620717411303428)
  %e118 = sext i32 %c359 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e118)
  %c362 = call i32 @wide(i128 5)
  %e119 = sext i32 %c362 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e119)
  %c365 = call i32 @wide(i128 0)
  %e120 = sext i32 %c365 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e120)
  %c368 = call i32 @wide(i128 590295810358705651712)
  %e121 = sext i32 %c368 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e121)
  call i32 (ptr, ...) @printf(ptr @newline)
  %c372 = call i32 @all(i2 0)
  %e122 = sext i32 %c372 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e122)
  %c375 = call i32 @all(i2 1)
  %e123 = sext i32 %c375 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e123)
  %c378 = call i32 @all(i2 -2)
  %e124 = sext i32 %c378 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e124)
  %c381 = call i32 @all(i2 -1)
  %e125 = sext i32 %c381 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e125)
  call i32 (ptr, ...) @printf(ptr @newline)
  call void @fill()
  call void @copy0(ptr @to, ptr @from, i8 -60)
  %m0 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m0)
  call void @fill()
  call void @copy1(ptr @to, ptr @from, i8 -55)
  %m1 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m1)
  call void @fill()
  call void @copy2(ptr @to, ptr @from, i8 -50)
  %m2 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m2)
  call void @fill()
  call void @copy3(ptr @to, ptr @from, i8 -45)
  %m3 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m3)
  call void @fill()
  call void @copy4(ptr @to, ptr @from, i8 -40)
  %m4 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m4)
  call void @fill()
  call void @copy5(ptr @to, ptr @from, i8 -35)
  %m5 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m5)
  call void @fill()
  call void @copy7(ptr @to, ptr @from, i8 -30)
  %m7 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m7)
  call void @fill()
  call void @copy8(ptr @to, ptr @from, i8 -25)
  %m8 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m8)
  call void @fill()
  call void @copy9(ptr @to, ptr @from, i8 -20)
  %m9 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m9)
  call void @fill()
  call void @copy12(ptr @to, ptr @from, i8 -15)
  %m12 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m12)
  call void @fill()
  call void @copy15(ptr @to, ptr @from, i8 -10)
  %m15 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m15)
  call void @fill()
  call void @copy16(ptr @to, ptr @from, i8 -5)
  %m16 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m16)
  call void @fill()
  call void @copy17(ptr @to, ptr @from, i8 0)
  %m17 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m17)
  call void @fill()
  call void @copy24(ptr @to, ptr @from, i8 5)
  %m24 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m24)
  call void @fill()
  call void @copy31(ptr @to, ptr @from, i8 10)
  %m31 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m31)
  call void @fill()
  call void @copy32(ptr @to, ptr @from, i8 15)
  %m32 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m32)
  call void @fill()
  call void @copy33(ptr @to, ptr @from, i8 20)
  %m33 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m33)
  call void @fill()
  call void @copy48(ptr @to, ptr @from, i8 25)
  %m48 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m48)
  call void @fill()
  call void @copy63(ptr @to, ptr @from, i8 30)
  %m63 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m63)
  call void @fill()
  call void @copy64(ptr @to, ptr @from, i8 35)
  %m64 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m64)
  call void @fill()
  call void @copy65(ptr @to, ptr @from, i8 40)
  %m65 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m65)
  call void @fill()
  call void @copy100(ptr @to, ptr @from, i8 45)
  %m100 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m100)
  call void @fill()
  call void @copy127(ptr @to, ptr @from, i8 50)
  %m127 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m127)
  call void @fill()
  call void @copy128(ptr @to, ptr @from, i8 55)
  %m128 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m128)
  call void @fill()
  call void @copy129(ptr @to, ptr @from, i8 60)
  %m129 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m129)
  call void @fill()
  call void @copy200(ptr @to, ptr @from, i8 65)
  %m200 = call i64 @sum(ptr @to)
  call i32 (ptr, ...) @printf(ptr @number, i64 %m200)
  call i32 (ptr, ...) @printf(ptr @newline)
  %a8x5 = call i8 @atomic8(ptr @cell, i8 5)
  %e152 = sext i8 %a8x5 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e152)
  %a8x3 = call i8 @atomic8(ptr @cell, i8 -3)
  %e153 = sext i8 %a8x3 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e153)
  %a8x99 = call i8 @atomic8(ptr @cell, i8 99)
  %e154 = sext i8 %a8x99 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e154)
  %a16x5 = call i16 @atomic16(ptr @cell, i16 5)
  %e155 = sext i16 %a16x5 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e155)
  %a16x3 = call i16 @atomic16(ptr @cell, i16 -3)
  %e156 = sext i16 %a16x3 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e156)
  %a16x99 = call i16 @atomic16(ptr @cell, i16 99)
  %e157 = sext i16 %a16x99 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e157)
  %a32x5 = call i32 @atomic32(ptr @cell, i32 5)
  %e158 = sext i32 %a32x5 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e158)
  %a32x3 = call i32 @atomic32(ptr @cell, i32 -3)
  %e159 = sext i32 %a32x3 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e159)
  %a32x99 = call i32 @atomic32(ptr @cell, i32 99)
  %e160 = sext i32 %a32x99 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e160)
  %a64x5 = call i64 @atomic64(ptr @cell, i64 5)
  call i32 (ptr, ...) @printf(ptr @number, i64 %a64x5)
  %a64x3 = call i64 @atomic64(ptr @cell, i64 -3)
  call i32 (ptr, ...) @printf(ptr @number, i64 %a64x3)
  %a64x99 = call i64 @atomic64(ptr @cell, i64 99)
  call i32 (ptr, ...) @printf(ptr @number, i64 %a64x99)
  call i32 (ptr, ...) @printf(ptr @newline)
  %mk = call i32 @masked(ptr @from, <4 x i32> <i32 0, i32 5, i32 1, i32 2>)
  %e164 = sext i32 %mk to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e164)
  %f500 = call i32 @fixed(i32 300, i32 500)
  %e165 = sext i32 %f500 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e165)
  %f1234 = call i32 @fixed(i32 -70000, i32 1234)
  %e166 = sext i32 %f1234 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e166)
  %f5 = call i32 @fixed(i32 0, i32 5)
  %e167 = sext i32 %f5 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e167)
  %tr = call { i64, i32, double } @triple(i64 -9, { i32, [2 x i16] } { i32 4, [2 x i16] [i16 5, i16 -6] })
  %t0 = extractvalue { i64, i32, double } %tr, 0
  %t1 = extractvalue { i64, i32, double } %tr, 1
  %t2 = extractvalue { i64, i32, double } %tr, 2
  %t3 = fptosi double %t2 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %t0)
  %e169 = sext i32 %t1 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e169)
  call i32 (ptr, ...) @printf(ptr @number, i64 %t3)
  %g1 = call i32 @conditions(i32 0, i32 0, i32 0, double 0.5)
  %e171 = sext i32 %g1 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e171)
  %g2 = call i32 @conditions(i32 0, i32 0, i32 0, double 2.5)
  %e172 = sext i32 %g2 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e172)
  %g3 = call i32 @conditions(i32 0, i32 0, i32 9, double 0.5)
  %e173 = sext i32 %g3 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e173)
  %g4 = call i32 @conditions(i32 0, i32 0, i32 9, double 2.5)
  %e174 = sext i32 %g4 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e174)
  %g5 = call i32 @conditions(i32 0, i32 5, i32 0, double 0.5)
  %e175 = sext i32 %g5 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e175)
  %g6 = call i32 @conditions(i32 0, i32 5, i32 0, double 2.5)
  %e176 = sext i32 %g6 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e176)
  %g7 = call i32 @conditions(i32 0, i32 5, i32 9, double 0.5)
  %e177 = sext i32 %g7 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e177)
  %g8 = call i32 @conditions(i32 0, i32 5, i32 9, double 2.5)
  %e178 = sext i32 %g8 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e178)
  %g9 = call i32 @conditions(i32 3, i32 0, i32 0, double 0.5)
  %e179 = sext i32 %g9 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e179)
  %g10 = call i32 @conditions(i32 3, i32 0, i32 0, double 2.5)
  %e180 = sext i32 %g10 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e180)
  %g11 = call i32 @conditions(i32 3, i32 0, i32 9, double 0.5)
  %e181 = sext i32 %g11 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e181)
  %g12 = call i32 @conditions(i32 3, i32 0, i32 9, double 2.5)
  %e182 = sext i32 %g12 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e182)
  %g13 = call i32 @conditions(i32 3, i32 5, i32 0, double 0.5)
  %e183 = sext i32 %g13 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e183)
  %g14 = call i32 @conditions(i32 3, i32 5, i32 0, double 2.5)
  %e184 = sext i32 %g14 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e184)
  %g15 = call i32 @conditions(i32 3, i32 5, i32 9, double 0.5)
  %e185 = sext i32 %g15 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e185)
  %g16 = call i32 @conditions(i32 3, i32 5, i32 9, double 2.5)
  %e186 = sext i32 %g16 to i64
  call i32 (ptr, ...) @printf(ptr @number, i64 %e186)
  call i32 (ptr, ...) @printf(ptr @newline)
  ret i32 0
}
