; Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
; under the Apache License v2.0 with LLVM Exceptions.
; See LICENSE for license information.
; SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
; ModuleID = 'tests/codegen/inline-asm.c'
source_filename = "tests/codegen/inline-asm.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

module asm ".text"
module asm ".globl module_function"
module asm ".type module_function, @function"
module asm "module_function:"
module asm "\09leal 5(%rdi,%rdi), %eax"
module asm "\09ret"
module asm ".size module_function, .-module_function"

%struct.Pair = type { i16, i16 }

@table = dso_local global [4 x i32] [i32 10, i32 20, i32 30, i32 40], align 16
@counter = internal global i32 3, align 4
@.str = private unnamed_addr constant [7 x i8] c"%d %d\0A\00", align 1
@.str.1 = private unnamed_addr constant [11 x i8] c"%llx %llx\0A\00", align 1
@.str.2 = private unnamed_addr constant [4 x i8] c"%d\0A\00", align 1
@.str.3 = private unnamed_addr constant [10 x i8] c"%d %d %d\0A\00", align 1
@.str.4 = private unnamed_addr constant [7 x i8] c"%f %d\0A\00", align 1
@.str.5 = private unnamed_addr constant [12 x i8] c"%d %ld %ld\0A\00", align 1
@.str.6 = private unnamed_addr constant [17 x i8] c"%d %d %llu %llu\0A\00", align 1
@.str.7 = private unnamed_addr constant [7 x i8] c"%s %d\0A\00", align 1

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @add(i32 noundef %0, i32 noundef %1) #0 {
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  store i32 %0, ptr %3, align 4
  store i32 %1, ptr %4, align 4
  %5 = load i32, ptr %3, align 4
  %6 = load i32, ptr %4, align 4
  %7 = call i32 asm "addl $1, $0", "=r,r,0,~{cc},~{dirflag},~{fpsr},~{flags}"(i32 %6, i32 %5) #5, !srcloc !6
  store i32 %7, ptr %3, align 4
  %8 = load i32, ptr %3, align 4
  ret i32 %8
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i64 @multiply(i64 noundef %0, i64 noundef %1, ptr noundef %2) #0 {
  %4 = alloca i64, align 8
  %5 = alloca i64, align 8
  %6 = alloca ptr, align 8
  %7 = alloca i64, align 8
  store i64 %0, ptr %4, align 8
  store i64 %1, ptr %5, align 8
  store ptr %2, ptr %6, align 8
  %8 = load ptr, ptr %6, align 8
  %9 = load i64, ptr %4, align 8
  %10 = load i64, ptr %5, align 8
  %11 = call { i64, i64 } asm "mulq $3", "={ax},={dx},{ax},rm,~{cc},~{dirflag},~{fpsr},~{flags}"(i64 %9, i64 %10) #6, !srcloc !7
  %12 = extractvalue { i64, i64 } %11, 0
  %13 = extractvalue { i64, i64 } %11, 1
  store i64 %12, ptr %7, align 8
  store i64 %13, ptr %8, align 8
  %14 = load i64, ptr %7, align 8
  ret i64 %14
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @divide(i32 noundef %0, i32 noundef %1, ptr noundef %2) #0 {
  %4 = alloca i32, align 4
  %5 = alloca i32, align 4
  %6 = alloca ptr, align 8
  %7 = alloca i32, align 4
  store i32 %0, ptr %4, align 4
  store i32 %1, ptr %5, align 4
  store ptr %2, ptr %6, align 8
  %8 = load ptr, ptr %6, align 8
  %9 = load i32, ptr %4, align 4
  %10 = load i32, ptr %5, align 4
  %11 = call { i32, i32 } asm "cltd\0A\09idivl $3", "=&{ax},=&{dx},0,r,~{dirflag},~{fpsr},~{flags}"(i32 %9, i32 %10) #5, !srcloc !8
  %12 = extractvalue { i32, i32 } %11, 0
  %13 = extractvalue { i32, i32 } %11, 1
  store i32 %12, ptr %7, align 4
  store i32 %13, ptr %8, align 4
  %14 = load i32, ptr %7, align 4
  ret i32 %14
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @memory(ptr noundef %0, i64 noundef %1, i32 noundef %2) #0 {
  %4 = alloca ptr, align 8
  %5 = alloca i64, align 8
  %6 = alloca i32, align 4
  store ptr %0, ptr %4, align 8
  store i64 %1, ptr %5, align 8
  store i32 %2, ptr %6, align 4
  %7 = load ptr, ptr %4, align 8
  %8 = load i64, ptr %5, align 8
  %9 = getelementptr inbounds i32, ptr %7, i64 %8
  %10 = load i32, ptr %6, align 4
  call void asm sideeffect "addl $1, $0\0A\09incl $2", "=*m,ri,*m,*m,~{memory},~{dirflag},~{fpsr},~{flags}"(ptr elementtype(i32) %9, i32 %10, ptr elementtype(i32) @counter, ptr elementtype(i32) %9) #7, !srcloc !9
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @modifiers(i32 noundef %0) #0 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  %4 = alloca i8, align 1
  store i32 %0, ptr %2, align 4
  %5 = load i32, ptr %2, align 4
  %6 = call i32 asm "movb ${1:b}, ${0:b}\0A\09movzbl ${1:h}, ${0:k}\0A\09movw ${0:w}, ${0:w}\0A\09movq ${0:q}, ${0:q}", "=Q,Q,~{dirflag},~{fpsr},~{flags}"(i32 %5) #5, !srcloc !10
  store i32 %6, ptr %3, align 4
  %7 = call i8 asm "setnz $0 # ${1:c} ${2:a} ${1:n}", "=q,i,r,~{dirflag},~{fpsr},~{flags}"(i32 12, ptr %2) #5, !srcloc !11
  store i8 %7, ptr %4, align 1
  %8 = load i32, ptr %3, align 4
  %9 = call i32 asm "leal ${1:c}($0), $0", "=r,i,0,~{dirflag},~{fpsr},~{flags}"(i32 100, i32 %8) #5, !srcloc !12
  store i32 %9, ptr %3, align 4
  %10 = load i32, ptr %3, align 4
  %11 = call i32 asm "addl $$${1:n}, $0", "=r,i,0,~{dirflag},~{fpsr},~{flags}"(i32 7, i32 %10) #5, !srcloc !13
  store i32 %11, ptr %3, align 4
  %12 = load i32, ptr %3, align 4
  ret i32 %12
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @flags(i32 noundef %0, i32 noundef %1) #0 {
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  %5 = alloca i8, align 1
  %6 = alloca i8, align 1
  %7 = alloca i32, align 4
  store i32 %0, ptr %3, align 4
  store i32 %1, ptr %4, align 4
  %8 = load i32, ptr %3, align 4
  %9 = load i32, ptr %4, align 4
  %10 = call { i8, i8, i32 } asm "cmpl $4, $3", "={@ccb},={@ccz},={@ccs},r,r,~{dirflag},~{fpsr},~{flags}"(i32 %8, i32 %9) #5, !srcloc !14
  %11 = extractvalue { i8, i8, i32 } %10, 0
  %12 = extractvalue { i8, i8, i32 } %10, 1
  %13 = extractvalue { i8, i8, i32 } %10, 2
  %14 = icmp ult i8 %11, 2
  call void @llvm.assume(i1 %14)
  store i8 %11, ptr %5, align 1
  %15 = icmp ult i8 %12, 2
  call void @llvm.assume(i1 %15)
  store i8 %12, ptr %6, align 1
  %16 = icmp ult i32 %13, 2
  call void @llvm.assume(i1 %16)
  store i32 %13, ptr %7, align 4
  %17 = load i8, ptr %5, align 1
  %18 = trunc i8 %17 to i1
  %19 = zext i1 %18 to i32
  %20 = load i8, ptr %6, align 1
  %21 = trunc i8 %20 to i1
  %22 = zext i1 %21 to i32
  %23 = shl i32 %22, 1
  %24 = or i32 %19, %23
  %25 = load i32, ptr %7, align 4
  %26 = shl i32 %25, 2
  %27 = or i32 %24, %26
  ret i32 %27
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write)
declare void @llvm.assume(i1 noundef) #1

; Function Attrs: noinline nounwind optnone uwtable
define dso_local double @vectors(double noundef %0, float noundef %1, <2 x i64> noundef %2, ptr noundef %3) #2 {
  %5 = alloca double, align 8
  %6 = alloca float, align 4
  %7 = alloca <2 x i64>, align 16
  %8 = alloca ptr, align 8
  %9 = alloca double, align 8
  %10 = alloca float, align 4
  %11 = alloca <2 x i64>, align 16
  %12 = alloca [4 x i32], align 16
  store double %0, ptr %5, align 8
  store float %1, ptr %6, align 4
  store <2 x i64> %2, ptr %7, align 16
  store ptr %3, ptr %8, align 8
  store float 5.000000e-01, ptr %10, align 4
  %13 = load double, ptr %5, align 8
  %14 = load double, ptr %5, align 8
  %15 = call double asm "addsd $2, $0", "=x,0,x,~{xmm3},~{dirflag},~{fpsr},~{flags}"(double %13, double %14) #5, !srcloc !15
  store double %15, ptr %9, align 8
  %16 = load float, ptr %10, align 4
  %17 = load float, ptr %6, align 4
  %18 = call float asm "mulss $1, $0", "=x,xm,0,~{dirflag},~{fpsr},~{flags}"(float %17, float %16) #6, !srcloc !16
  store float %18, ptr %10, align 4
  %19 = load <2 x i64>, ptr %7, align 16
  %20 = load <2 x i64>, ptr %7, align 16
  %21 = call <2 x i64> asm "paddd $1, $0", "=x,x,0,~{dirflag},~{fpsr},~{flags}"(<2 x i64> %19, <2 x i64> %20) #5, !srcloc !17
  store <2 x i64> %21, ptr %11, align 16
  %22 = getelementptr inbounds [4 x i32], ptr %12, i64 0, i64 0
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %22, ptr align 16 %11, i64 16, i1 false)
  %23 = getelementptr inbounds [4 x i32], ptr %12, i64 0, i64 0
  %24 = load i32, ptr %23, align 16
  %25 = getelementptr inbounds [4 x i32], ptr %12, i64 0, i64 1
  %26 = load i32, ptr %25, align 4
  %27 = mul nsw i32 %26, 10
  %28 = add nsw i32 %24, %27
  %29 = getelementptr inbounds [4 x i32], ptr %12, i64 0, i64 2
  %30 = load i32, ptr %29, align 8
  %31 = mul nsw i32 %30, 100
  %32 = add nsw i32 %28, %31
  %33 = getelementptr inbounds [4 x i32], ptr %12, i64 0, i64 3
  %34 = load i32, ptr %33, align 4
  %35 = mul nsw i32 %34, 1000
  %36 = add nsw i32 %32, %35
  %37 = load ptr, ptr %8, align 8
  store i32 %36, ptr %37, align 4
  %38 = load double, ptr %9, align 8
  %39 = load float, ptr %10, align 4
  %40 = fpext float %39 to double
  %41 = fadd double %38, %40
  ret double %41
}

; Function Attrs: nocallback nofree nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias nocapture writeonly, ptr noalias nocapture readonly, i64, i1 immarg) #3

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @jump(i32 noundef %0) #0 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %3, align 4
  %4 = load i32, ptr %3, align 4
  callbr void asm sideeffect "testl $0, $0\0A\09jz ${1:l}\0A\09js ${2:l}", "r,!i,!i,~{cc},~{dirflag},~{fpsr},~{flags}"(i32 %4) #7
          to label %5 [label %6, label %7], !srcloc !18

5:                                                ; preds = %1
  store i32 1, ptr %2, align 4
  br label %8

6:                                                ; preds = %1
  store i32 0, ptr %2, align 4
  br label %8

7:                                                ; preds = %1
  store i32 -1, ptr %2, align 4
  br label %8

8:                                                ; preds = %7, %6, %5
  %9 = load i32, ptr %2, align 4
  ret i32 %9
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @clobbers(i32 noundef %0, i32 noundef %1, i32 noundef %2, i32 noundef %3) #0 {
  %5 = alloca i32, align 4
  %6 = alloca i32, align 4
  %7 = alloca i32, align 4
  %8 = alloca i32, align 4
  %9 = alloca i32, align 4
  %10 = alloca i32, align 4
  %11 = alloca i32, align 4
  %12 = alloca i32, align 4
  store i32 %0, ptr %5, align 4
  store i32 %1, ptr %6, align 4
  store i32 %2, ptr %7, align 4
  store i32 %3, ptr %8, align 4
  %13 = load i32, ptr %5, align 4
  %14 = load i32, ptr %6, align 4
  %15 = mul nsw i32 %13, %14
  store i32 %15, ptr %9, align 4
  %16 = load i32, ptr %6, align 4
  %17 = load i32, ptr %7, align 4
  %18 = mul nsw i32 %16, %17
  store i32 %18, ptr %10, align 4
  %19 = load i32, ptr %7, align 4
  %20 = load i32, ptr %8, align 4
  %21 = mul nsw i32 %19, %20
  store i32 %21, ptr %11, align 4
  %22 = load i32, ptr %5, align 4
  %23 = load i32, ptr %8, align 4
  %24 = mul nsw i32 %22, %23
  store i32 %24, ptr %12, align 4
  call void asm sideeffect "xorl %ebx, %ebx\0A\09xorl %r12d, %r12d\0A\09xorl %r13d, %r13d\0A\09xorl %r14d, %r14d\0A\09xorl %r15d, %r15d\0A\09xorl %eax, %eax\0A\09xorl %ecx, %ecx\0A\09xorl %edx, %edx\0A\09xorl %esi, %esi\0A\09xorl %edi, %edi", "~{rax},~{rbx},~{rcx},~{rdx},~{rsi},~{rdi},~{r12},~{r13},~{r14},~{r15},~{cc},~{dirflag},~{fpsr},~{flags}"() #7, !srcloc !19
  %25 = load i32, ptr %5, align 4
  %26 = load i32, ptr %6, align 4
  %27 = mul nsw i32 2, %26
  %28 = add nsw i32 %25, %27
  %29 = load i32, ptr %7, align 4
  %30 = mul nsw i32 3, %29
  %31 = add nsw i32 %28, %30
  %32 = load i32, ptr %8, align 4
  %33 = mul nsw i32 4, %32
  %34 = add nsw i32 %31, %33
  %35 = load i32, ptr %9, align 4
  %36 = mul nsw i32 5, %35
  %37 = add nsw i32 %34, %36
  %38 = load i32, ptr %10, align 4
  %39 = mul nsw i32 6, %38
  %40 = add nsw i32 %37, %39
  %41 = load i32, ptr %11, align 4
  %42 = mul nsw i32 7, %41
  %43 = add nsw i32 %40, %42
  %44 = load i32, ptr %12, align 4
  %45 = mul nsw i32 8, %44
  %46 = add nsw i32 %43, %45
  ret i32 %46
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i64 @loop(i64 noundef %0) #0 {
  %2 = alloca i64, align 8
  %3 = alloca i64, align 8
  store i64 %0, ptr %2, align 8
  store i64 0, ptr %3, align 8
  %4 = load i64, ptr %3, align 8
  %5 = load i64, ptr %2, align 8
  %6 = call { i64, i64 } asm "1:\09addq $1, $0\0A\09decq $1\0A\09jnz 1b", "=r,={cx},0,1,~{cc},~{dirflag},~{fpsr},~{flags}"(i64 %4, i64 %5) #5, !srcloc !20
  %7 = extractvalue { i64, i64 } %6, 0
  %8 = extractvalue { i64, i64 } %6, 1
  store i64 %7, ptr %3, align 8
  store i64 %8, ptr %2, align 8
  %9 = load i64, ptr %3, align 8
  ret i64 %9
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i64 @call(i64 noundef %0, i64 noundef %1) #0 {
  %3 = alloca i64, align 8
  %4 = alloca i64, align 8
  %5 = alloca i64, align 8
  store i64 %0, ptr %3, align 8
  store i64 %1, ptr %4, align 8
  %6 = load i64, ptr %3, align 8
  %7 = load i64, ptr %4, align 8
  %8 = call { i64, i64, i64 } asm "call ${3:P}", "={ax},={di},={si},i,1,2,~{rcx},~{rdx},~{r8},~{r9},~{r10},~{r11},~{cc},~{memory},~{dirflag},~{fpsr},~{flags}"(ptr @callee, i64 %6, i64 %7) #7, !srcloc !21
  %9 = extractvalue { i64, i64, i64 } %8, 0
  %10 = extractvalue { i64, i64, i64 } %8, 1
  %11 = extractvalue { i64, i64, i64 } %8, 2
  store i64 %9, ptr %5, align 8
  store i64 %10, ptr %3, align 8
  store i64 %11, ptr %4, align 8
  %12 = load i64, ptr %5, align 8
  ret i64 %12
}

; Function Attrs: noinline nounwind optnone uwtable
define internal i64 @callee(i64 noundef %0, i64 noundef %1) #0 {
  %3 = alloca i64, align 8
  %4 = alloca i64, align 8
  store i64 %0, ptr %3, align 8
  store i64 %1, ptr %4, align 8
  %5 = load i64, ptr %3, align 8
  %6 = mul nsw i64 %5, 100
  %7 = load i64, ptr %4, align 8
  %8 = add nsw i64 %6, %7
  ret i64 %8
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @aggregate(i32 %0) #0 {
  %2 = alloca %struct.Pair, align 2
  %3 = alloca %struct.Pair, align 2
  store i32 %0, ptr %3, align 2
  %4 = load i32, ptr %3, align 2
  %5 = call i32 asm "roll $$16, $0", "=r,0,~{dirflag},~{fpsr},~{flags}"(i32 %4) #5, !srcloc !22
  store i32 %5, ptr %3, align 2
  call void @llvm.memcpy.p0.p0.i64(ptr align 2 %2, ptr align 2 %3, i64 4, i1 false)
  %6 = load i32, ptr %2, align 2
  ret i32 %6
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local { i64, i64 } @wide(i64 noundef %0, i64 noundef %1) #0 {
  %3 = alloca i128, align 16
  %4 = alloca i128, align 16
  %5 = alloca i128, align 16
  %6 = getelementptr inbounds { i64, i64 }, ptr %4, i32 0, i32 0
  store i64 %0, ptr %6, align 16
  %7 = getelementptr inbounds { i64, i64 }, ptr %4, i32 0, i32 1
  store i64 %1, ptr %7, align 8
  %8 = load i128, ptr %4, align 16
  store i128 %8, ptr %5, align 16
  %9 = load i128, ptr %5, align 16
  %10 = call i128 asm "xchgq %rax, %rdx", "=A,0,~{dirflag},~{fpsr},~{flags}"(i128 %9) #5, !srcloc !23
  store i128 %10, ptr %5, align 16
  %11 = load i128, ptr %5, align 16
  store i128 %11, ptr %3, align 16
  %12 = load { i64, i64 }, ptr %3, align 16
  ret { i64, i64 } %12
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local ptr @section() #0 {
  %1 = alloca ptr, align 8
  %2 = call ptr asm ".pushsection .rodata.text,\22a\22,@progbits\0A.Ltext${:uid}:\0A\09.asciz \22from a section\22\0A.popsection\0A\09leaq .Ltext${:uid}(%rip), $0", "=r,~{dirflag},~{fpsr},~{flags}"() #5, !srcloc !24
  store ptr %2, ptr %1, align 8
  %3 = load ptr, ptr %1, align 8
  ret ptr %3
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @variants(i32 noundef %0) #0 {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
  %3 = load i32, ptr %2, align 4
  %4 = call i32 asm "$(addl $1, $0$|add $0, $1$)", "=r,imr,0,~{dirflag},~{fpsr},~{flags}"(i32 9, i32 %3) #6, !srcloc !25
  store i32 %4, ptr %2, align 4
  %5 = load i32, ptr %2, align 4
  ret i32 %5
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @main() #2 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  %5 = alloca <4 x i32>, align 16
  %6 = alloca i32, align 4
  %7 = alloca i64, align 8
  %8 = alloca i32, align 4
  %9 = alloca i32, align 4
  %10 = alloca i64, align 8
  %11 = alloca i32, align 4
  %12 = alloca double, align 8
  %13 = alloca %struct.Pair, align 2
  %14 = alloca %struct.Pair, align 2
  %15 = alloca i128, align 16
  %16 = alloca i128, align 16
  %17 = alloca i128, align 16
  store i32 0, ptr %6, align 4
  %18 = call i32 @module_function(i32 noundef 4)
  %19 = call i32 @add(i32 noundef 3, i32 noundef 4)
  %20 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %18, i32 noundef %19)
  %21 = call i64 @multiply(i64 noundef 81985529216486895, i64 noundef -81985529216486896, ptr noundef %7)
  store i64 %21, ptr %10, align 8
  %22 = load i64, ptr %10, align 8
  %23 = load i64, ptr %7, align 8
  %24 = call i32 (ptr, ...) @printf(ptr noundef @.str.1, i64 noundef %22, i64 noundef %23)
  %25 = call i32 @divide(i32 noundef -100, i32 noundef 7, ptr noundef %8)
  store i32 %25, ptr %11, align 4
  %26 = load i32, ptr %11, align 4
  %27 = load i32, ptr %8, align 4
  %28 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %26, i32 noundef %27)
  call void @memory(ptr noundef @table, i64 noundef 2, i32 noundef 5)
  %29 = load i32, ptr getelementptr inbounds ([4 x i32], ptr @table, i64 0, i64 2), align 8
  %30 = load i32, ptr @counter, align 4
  %31 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %29, i32 noundef %30)
  %32 = call i32 @modifiers(i32 noundef 4660)
  %33 = call i32 (ptr, ...) @printf(ptr noundef @.str.2, i32 noundef %32)
  %34 = call i32 @flags(i32 noundef 1, i32 noundef 2)
  %35 = call i32 @flags(i32 noundef 2, i32 noundef 2)
  %36 = call i32 @flags(i32 noundef 3, i32 noundef 2)
  %37 = call i32 (ptr, ...) @printf(ptr noundef @.str.3, i32 noundef %34, i32 noundef %35, i32 noundef %36)
  store i32 4, ptr %1, align 4
  store i32 3, ptr %2, align 4
  store i32 2, ptr %3, align 4
  store i32 1, ptr %4, align 4
  %38 = load i32, ptr %4, align 4
  %39 = insertelement <4 x i32> poison, i32 %38, i32 0
  %40 = load i32, ptr %3, align 4
  %41 = insertelement <4 x i32> %39, i32 %40, i32 1
  %42 = load i32, ptr %2, align 4
  %43 = insertelement <4 x i32> %41, i32 %42, i32 2
  %44 = load i32, ptr %1, align 4
  %45 = insertelement <4 x i32> %43, i32 %44, i32 3
  store <4 x i32> %45, ptr %5, align 16
  %46 = load <4 x i32>, ptr %5, align 16
  %47 = bitcast <4 x i32> %46 to <2 x i64>
  %48 = call double @vectors(double noundef 1.250000e+00, float noundef 3.000000e+00, <2 x i64> noundef %47, ptr noundef %9)
  store double %48, ptr %12, align 8
  %49 = load double, ptr %12, align 8
  %50 = load i32, ptr %9, align 4
  %51 = call i32 (ptr, ...) @printf(ptr noundef @.str.4, double noundef %49, i32 noundef %50)
  %52 = call i32 @jump(i32 noundef 0)
  %53 = call i32 @jump(i32 noundef -5)
  %54 = call i32 @jump(i32 noundef 5)
  %55 = call i32 (ptr, ...) @printf(ptr noundef @.str.3, i32 noundef %52, i32 noundef %53, i32 noundef %54)
  %56 = call i32 @clobbers(i32 noundef 1, i32 noundef 2, i32 noundef 3, i32 noundef 4)
  %57 = call i64 @loop(i64 noundef 10)
  %58 = call i64 @call(i64 noundef 12, i64 noundef 34)
  %59 = call i32 (ptr, ...) @printf(ptr noundef @.str.5, i32 noundef %56, i64 noundef %57, i64 noundef %58)
  %60 = getelementptr inbounds %struct.Pair, ptr %14, i32 0, i32 0
  store i16 1, ptr %60, align 2
  %61 = getelementptr inbounds %struct.Pair, ptr %14, i32 0, i32 1
  store i16 2, ptr %61, align 2
  %62 = load i32, ptr %14, align 2
  %63 = call i32 @aggregate(i32 %62)
  store i32 %63, ptr %13, align 2
  store i128 129127208515966861321, ptr %16, align 16
  %64 = getelementptr inbounds { i64, i64 }, ptr %16, i32 0, i32 0
  %65 = load i64, ptr %64, align 16
  %66 = getelementptr inbounds { i64, i64 }, ptr %16, i32 0, i32 1
  %67 = load i64, ptr %66, align 8
  %68 = call { i64, i64 } @wide(i64 noundef %65, i64 noundef %67)
  %69 = getelementptr inbounds { i64, i64 }, ptr %17, i32 0, i32 0
  %70 = extractvalue { i64, i64 } %68, 0
  store i64 %70, ptr %69, align 16
  %71 = getelementptr inbounds { i64, i64 }, ptr %17, i32 0, i32 1
  %72 = extractvalue { i64, i64 } %68, 1
  store i64 %72, ptr %71, align 8
  %73 = load i128, ptr %17, align 16
  store i128 %73, ptr %15, align 16
  %74 = getelementptr inbounds %struct.Pair, ptr %13, i32 0, i32 0
  %75 = load i16, ptr %74, align 2
  %76 = sext i16 %75 to i32
  %77 = getelementptr inbounds %struct.Pair, ptr %13, i32 0, i32 1
  %78 = load i16, ptr %77, align 2
  %79 = sext i16 %78 to i32
  %80 = load i128, ptr %15, align 16
  %81 = trunc i128 %80 to i64
  %82 = load i128, ptr %15, align 16
  %83 = lshr i128 %82, 64
  %84 = trunc i128 %83 to i64
  %85 = call i32 (ptr, ...) @printf(ptr noundef @.str.6, i32 noundef %76, i32 noundef %79, i64 noundef %81, i64 noundef %84)
  %86 = call ptr @section()
  %87 = call i32 @variants(i32 noundef 1)
  %88 = call i32 (ptr, ...) @printf(ptr noundef @.str.7, ptr noundef %86, i32 noundef %87)
  ret i32 0
}

declare i32 @printf(ptr noundef, ...) #4

declare i32 @module_function(i32 noundef) #4

attributes #0 = { noinline nounwind optnone uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write) }
attributes #2 = { noinline nounwind optnone uwtable "frame-pointer"="all" "min-legal-vector-width"="128" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nocallback nofree nounwind willreturn memory(argmem: readwrite) }
attributes #4 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { nounwind memory(none) }
attributes #6 = { nounwind memory(read) }
attributes #7 = { nounwind }

!llvm.module.flags = !{!0, !1, !2, !3, !4}
!llvm.ident = !{!5}

!0 = !{i32 1, !"wchar_size", i32 4}
!1 = !{i32 8, !"PIC Level", i32 2}
!2 = !{i32 7, !"PIE Level", i32 2}
!3 = !{i32 7, !"uwtable", i32 2}
!4 = !{i32 7, !"frame-pointer", i32 2}
!5 = !{!"Ubuntu clang version 18.1.3 (1ubuntu1)"}
!6 = !{i64 509}
!7 = !{i64 658}
!8 = !{i64 807, i64 814}
!9 = !{i64 974, i64 988}
!10 = !{i64 1129, i64 1145, i64 1164, i64 1181}
!11 = !{i64 1233}
!12 = !{i64 1300}
!13 = !{i64 1356}
!14 = !{i64 1502}
!15 = !{i64 1753}
!16 = !{i64 1820}
!17 = !{i64 1869}
!18 = !{i64 2100, i64 2115, i64 2130}
!19 = !{i64 2358, i64 2378, i64 2401, i64 2424, i64 2447, i64 2470, i64 2491, i64 2517, i64 2538, i64 2559}
!20 = !{i64 2792, i64 2810, i64 2821}
!21 = !{i64 3013}
!22 = !{i64 3240}
!23 = !{i64 3355}
!24 = !{i64 3475, i64 3519, i64 3530, i64 3559, i64 3572}
!25 = !{i64 3672}
