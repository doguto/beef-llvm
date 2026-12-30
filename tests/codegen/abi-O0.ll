; Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
; under the Apache License v2.0 with LLVM Exceptions.
; See LICENSE for license information.
; SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception


target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

%struct.s1 = type { i32 }
%struct.s2 = type { i64, double }
%struct.s3 = type { double, double }
%struct.s4 = type { i32, i32, i32, float }
%struct.ch = type { [7 x i8] }
%struct.ld = type { x86_fp80 }
%struct.mix = type { i8, %struct.s3, i16 }
%struct.anon = type { i8, ptr, i16, ptr }
%struct.big = type { [9 x i64] }
%struct.__va_list_tag = type { i32, i32, ptr, ptr }

@.str = private unnamed_addr constant [18 x i8] c"%d%d%d%d%d%d%d%d \00", align 1
@.str.1 = private unnamed_addr constant [4 x i8] c"%s\0A\00", align 1
@tls = dso_local thread_local global i32 5, align 4
@tls2 = internal thread_local global i64 7, align 8
@errno_like = dso_local thread_local global i32 0, align 4
@go.l = internal global [3 x ptr] [ptr blockaddress(@go, %9), ptr blockaddress(@go, %12), ptr blockaddress(@go, %15)], align 16
@.str.2 = private unnamed_addr constant [6 x i8] c"alpha\00", align 1
@.str.3 = private unnamed_addr constant [5 x i8] c"beta\00", align 1
@.str.4 = private unnamed_addr constant [6 x i8] c"gamma\00", align 1
@names = dso_local global [3 x ptr] [ptr @.str.2, ptr @.str.3, ptr @.str.4], align 16
@init = dso_local global [5 x i32] [i32 1, i32 2, i32 3, i32 0, i32 0], align 16
@__const.main.a = private unnamed_addr constant %struct.s1 { i32 3 }, align 4
@.str.5 = private unnamed_addr constant [4 x i8] c"%d\0A\00", align 1
@__const.main.b = private unnamed_addr constant %struct.s2 { i64 3, double 2.500000e+00 }, align 8
@__const.main.c = private unnamed_addr constant %struct.s2 { i64 5, double 1.500000e+00 }, align 8
@.str.6 = private unnamed_addr constant [8 x i8] c"%ld %g\0A\00", align 1
@__const.main.d = private unnamed_addr constant %struct.s3 { double 1.000000e+00, double 2.000000e+00 }, align 8
@__const.main.e = private unnamed_addr constant %struct.s3 { double 3.000000e+00, double 4.000000e+00 }, align 8
@.str.7 = private unnamed_addr constant [7 x i8] c"%g %g\0A\00", align 1
@__const.main.g = private unnamed_addr constant %struct.s4 { i32 1, i32 2, i32 3, float 4.000000e+00 }, align 4
@.str.8 = private unnamed_addr constant [13 x i8] c"%d %d %d %g\0A\00", align 1
@.str.9 = private unnamed_addr constant [9 x i8] c"%ld %ld\0A\00", align 1
@__const.main.j = private unnamed_addr constant %struct.ch { [7 x i8] c"abcdef\00" }, align 1
@__const.main.l = private unnamed_addr constant %struct.ld { x86_fp80 0xK4000D000000000000000 }, align 16
@.str.10 = private unnamed_addr constant [5 x i8] c"%Lg\0A\00", align 1
@__const.main.m = private unnamed_addr constant %struct.mix { i8 1, %struct.s3 { double 2.000000e+00, double 3.000000e+00 }, i16 4 }, align 8
@.str.11 = private unnamed_addr constant [13 x i8] c"%d %g %g %d\0A\00", align 1
@.str.12 = private unnamed_addr constant [9 x i8] c"%lx %lx\0A\00", align 1
@.str.13 = private unnamed_addr constant [4 x i8] c"%g\0A\00", align 1
@.str.14 = private unnamed_addr constant [23 x i8] c"iiiiiiidddddddddlLsbBi\00", align 1
@.str.15 = private unnamed_addr constant [5 x i8] c"four\00", align 1
@.str.16 = private unnamed_addr constant [17 x i8] c"%ld %d %d %d %d\0A\00", align 1
@.str.17 = private unnamed_addr constant [4 x i8] c"%d \00", align 1
@tab = internal global [3 x ptr] [ptr @a1, ptr @a2, ptr @a1], align 16
@zero = internal global [1000 x i32] zeroinitializer, align 16
@.str.18 = private unnamed_addr constant [19 x i8] c"%s %d %d %d %d %s\0A\00", align 1
@cst = internal global %struct.anon { i8 1, ptr getelementptr (i8, ptr @init, i64 8), i16 3, ptr @.str.19 }, align 8
@.str.19 = private unnamed_addr constant [6 x i8] c"hello\00", align 1

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @f1(i32 %0, i32 noundef %1) #0 {
  %3 = alloca %struct.s1, align 4
  %4 = alloca %struct.s1, align 4
  %5 = alloca i32, align 4
  %6 = getelementptr inbounds %struct.s1, ptr %4, i32 0, i32 0
  store i32 %0, ptr %6, align 4
  store i32 %1, ptr %5, align 4
  %7 = load i32, ptr %5, align 4
  %8 = getelementptr inbounds %struct.s1, ptr %4, i32 0, i32 0
  %9 = load i32, ptr %8, align 4
  %10 = add nsw i32 %9, %7
  store i32 %10, ptr %8, align 4
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %3, ptr align 4 %4, i64 4, i1 false)
  %11 = getelementptr inbounds %struct.s1, ptr %3, i32 0, i32 0
  %12 = load i32, ptr %11, align 4
  ret i32 %12
}

; Function Attrs: nocallback nofree nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias nocapture writeonly, ptr noalias nocapture readonly, i64, i1 immarg) #1

; Function Attrs: noinline nounwind optnone uwtable
define dso_local { i64, double } @f2(i64 %0, double %1, i64 %2, double %3) #0 {
  %5 = alloca %struct.s2, align 8
  %6 = alloca %struct.s2, align 8
  %7 = alloca %struct.s2, align 8
  %8 = getelementptr inbounds { i64, double }, ptr %6, i32 0, i32 0
  store i64 %0, ptr %8, align 8
  %9 = getelementptr inbounds { i64, double }, ptr %6, i32 0, i32 1
  store double %1, ptr %9, align 8
  %10 = getelementptr inbounds { i64, double }, ptr %7, i32 0, i32 0
  store i64 %2, ptr %10, align 8
  %11 = getelementptr inbounds { i64, double }, ptr %7, i32 0, i32 1
  store double %3, ptr %11, align 8
  %12 = getelementptr inbounds %struct.s2, ptr %7, i32 0, i32 0
  %13 = load i64, ptr %12, align 8
  %14 = getelementptr inbounds %struct.s2, ptr %6, i32 0, i32 0
  %15 = load i64, ptr %14, align 8
  %16 = add nsw i64 %15, %13
  store i64 %16, ptr %14, align 8
  %17 = getelementptr inbounds %struct.s2, ptr %7, i32 0, i32 1
  %18 = load double, ptr %17, align 8
  %19 = getelementptr inbounds %struct.s2, ptr %6, i32 0, i32 1
  %20 = load double, ptr %19, align 8
  %21 = fmul double %20, %18
  store double %21, ptr %19, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %5, ptr align 8 %6, i64 16, i1 false)
  %22 = load { i64, double }, ptr %5, align 8
  ret { i64, double } %22
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local { double, double } @f3(double %0, double %1, double %2, double %3) #0 {
  %5 = alloca %struct.s3, align 8
  %6 = alloca %struct.s3, align 8
  %7 = alloca %struct.s3, align 8
  %8 = getelementptr inbounds { double, double }, ptr %6, i32 0, i32 0
  store double %0, ptr %8, align 8
  %9 = getelementptr inbounds { double, double }, ptr %6, i32 0, i32 1
  store double %1, ptr %9, align 8
  %10 = getelementptr inbounds { double, double }, ptr %7, i32 0, i32 0
  store double %2, ptr %10, align 8
  %11 = getelementptr inbounds { double, double }, ptr %7, i32 0, i32 1
  store double %3, ptr %11, align 8
  %12 = getelementptr inbounds %struct.s3, ptr %7, i32 0, i32 1
  %13 = load double, ptr %12, align 8
  %14 = getelementptr inbounds %struct.s3, ptr %6, i32 0, i32 0
  %15 = load double, ptr %14, align 8
  %16 = fadd double %15, %13
  store double %16, ptr %14, align 8
  %17 = getelementptr inbounds %struct.s3, ptr %7, i32 0, i32 0
  %18 = load double, ptr %17, align 8
  %19 = getelementptr inbounds %struct.s3, ptr %6, i32 0, i32 1
  %20 = load double, ptr %19, align 8
  %21 = fsub double %20, %18
  store double %21, ptr %19, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %5, ptr align 8 %6, i64 16, i1 false)
  %22 = load { double, double }, ptr %5, align 8
  ret { double, double } %22
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local { i64, i64 } @f4(i64 %0, i64 %1) #0 {
  %3 = alloca %struct.s4, align 4
  %4 = alloca %struct.s4, align 4
  %5 = getelementptr inbounds { i64, i64 }, ptr %4, i32 0, i32 0
  store i64 %0, ptr %5, align 4
  %6 = getelementptr inbounds { i64, i64 }, ptr %4, i32 0, i32 1
  store i64 %1, ptr %6, align 4
  %7 = getelementptr inbounds %struct.s4, ptr %4, i32 0, i32 0
  %8 = load i32, ptr %7, align 4
  %9 = add nsw i32 %8, 1
  store i32 %9, ptr %7, align 4
  %10 = getelementptr inbounds %struct.s4, ptr %4, i32 0, i32 1
  %11 = load i32, ptr %10, align 4
  %12 = add nsw i32 %11, -1
  store i32 %12, ptr %10, align 4
  %13 = getelementptr inbounds %struct.s4, ptr %4, i32 0, i32 2
  %14 = load i32, ptr %13, align 4
  %15 = mul nsw i32 %14, 2
  store i32 %15, ptr %13, align 4
  %16 = getelementptr inbounds %struct.s4, ptr %4, i32 0, i32 3
  %17 = load float, ptr %16, align 4
  %18 = fdiv float %17, 2.000000e+00
  store float %18, ptr %16, align 4
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %3, ptr align 4 %4, i64 16, i1 false)
  %19 = load { i64, i64 }, ptr %3, align 4
  ret { i64, i64 } %19
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @f5(ptr dead_on_unwind noalias writable sret(%struct.big) align 8 %0, ptr noundef byval(%struct.big) align 8 %1, i32 noundef %2, ptr noundef byval(%struct.big) align 8 %3) #0 {
  %5 = alloca i32, align 4
  store i32 %2, ptr %5, align 4
  %6 = getelementptr inbounds %struct.big, ptr %3, i32 0, i32 0
  %7 = load i32, ptr %5, align 4
  %8 = sub nsw i32 8, %7
  %9 = sext i32 %8 to i64
  %10 = getelementptr inbounds [9 x i64], ptr %6, i64 0, i64 %9
  %11 = load i64, ptr %10, align 8
  %12 = getelementptr inbounds %struct.big, ptr %1, i32 0, i32 0
  %13 = load i32, ptr %5, align 4
  %14 = sext i32 %13 to i64
  %15 = getelementptr inbounds [9 x i64], ptr %12, i64 0, i64 %14
  %16 = load i64, ptr %15, align 8
  %17 = add nsw i64 %16, %11
  store i64 %17, ptr %15, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %0, ptr align 8 %1, i64 72, i1 false)
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i56 @f6(i56 %0) #0 {
  %2 = alloca %struct.ch, align 1
  %3 = alloca %struct.ch, align 1
  %4 = alloca i56, align 8
  %5 = alloca i56, align 8
  %6 = getelementptr inbounds %struct.ch, ptr %3, i32 0, i32 0
  store i56 %0, ptr %4, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %6, ptr align 8 %4, i64 7, i1 false)
  %7 = getelementptr inbounds %struct.ch, ptr %3, i32 0, i32 0
  %8 = getelementptr inbounds [7 x i8], ptr %7, i64 0, i64 1
  %9 = load i8, ptr %8, align 1
  %10 = sext i8 %9 to i32
  %11 = getelementptr inbounds %struct.ch, ptr %3, i32 0, i32 0
  %12 = getelementptr inbounds [7 x i8], ptr %11, i64 0, i64 3
  %13 = load i8, ptr %12, align 1
  %14 = sext i8 %13 to i32
  %15 = xor i32 %14, %10
  %16 = trunc i32 %15 to i8
  store i8 %16, ptr %12, align 1
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %2, ptr align 1 %3, i64 7, i1 false)
  %17 = getelementptr inbounds %struct.ch, ptr %2, i32 0, i32 0
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %5, ptr align 1 %17, i64 7, i1 false)
  %18 = load i56, ptr %5, align 8
  ret i56 %18
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local x86_fp80 @f7(ptr noundef byval(%struct.ld) align 16 %0) #0 {
  %2 = alloca %struct.ld, align 16
  %3 = getelementptr inbounds %struct.ld, ptr %0, i32 0, i32 0
  %4 = load x86_fp80, ptr %3, align 16
  %5 = fmul x86_fp80 %4, 0xK3FFFC000000000000000
  store x86_fp80 %5, ptr %3, align 16
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %2, ptr align 16 %0, i64 16, i1 false)
  %6 = load x86_fp80, ptr %2, align 16
  ret x86_fp80 %6
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @f8(ptr dead_on_unwind noalias writable sret(%struct.mix) align 8 %0, i32 noundef %1, ptr noundef byval(%struct.mix) align 8 %2, i32 noundef %3) #0 {
  %5 = alloca i32, align 4
  %6 = alloca i32, align 4
  store i32 %1, ptr %5, align 4
  store i32 %3, ptr %6, align 4
  %7 = load i32, ptr %5, align 4
  %8 = getelementptr inbounds %struct.mix, ptr %2, i32 0, i32 0
  %9 = load i8, ptr %8, align 8
  %10 = sext i8 %9 to i32
  %11 = add nsw i32 %10, %7
  %12 = trunc i32 %11 to i8
  store i8 %12, ptr %8, align 8
  %13 = load i32, ptr %6, align 4
  %14 = getelementptr inbounds %struct.mix, ptr %2, i32 0, i32 2
  %15 = load i16, ptr %14, align 8
  %16 = sext i16 %15 to i32
  %17 = add nsw i32 %16, %13
  %18 = trunc i32 %17 to i16
  store i16 %18, ptr %14, align 8
  %19 = load i32, ptr %5, align 4
  %20 = load i32, ptr %6, align 4
  %21 = mul nsw i32 %19, %20
  %22 = sitofp i32 %21 to double
  %23 = getelementptr inbounds %struct.mix, ptr %2, i32 0, i32 1
  %24 = getelementptr inbounds %struct.s3, ptr %23, i32 0, i32 1
  store double %22, ptr %24, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %0, ptr align 8 %2, i64 32, i1 false)
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local { i64, i64 } @i128(i32 noundef %0, i32 noundef %1, i32 noundef %2, i32 noundef %3, i32 noundef %4, i128 noundef %5, i64 noundef %6, i128 noundef %7) #0 {
  %9 = alloca i128, align 16
  %10 = alloca i32, align 4
  %11 = alloca i32, align 4
  %12 = alloca i32, align 4
  %13 = alloca i32, align 4
  %14 = alloca i32, align 4
  %15 = alloca i128, align 16
  %16 = alloca i64, align 8
  %17 = alloca i128, align 16
  store i32 %0, ptr %10, align 4
  store i32 %1, ptr %11, align 4
  store i32 %2, ptr %12, align 4
  store i32 %3, ptr %13, align 4
  store i32 %4, ptr %14, align 4
  store i128 %5, ptr %15, align 16
  store i64 %6, ptr %16, align 8
  store i128 %7, ptr %17, align 16
  %18 = load i128, ptr %15, align 16
  %19 = load i64, ptr %16, align 8
  %20 = sext i64 %19 to i128
  %21 = mul nsw i128 %18, %20
  %22 = load i128, ptr %17, align 16
  %23 = add nsw i128 %21, %22
  %24 = load i32, ptr %10, align 4
  %25 = sext i32 %24 to i128
  %26 = sub nsw i128 %23, %25
  %27 = load i32, ptr %11, align 4
  %28 = sext i32 %27 to i128
  %29 = add nsw i128 %26, %28
  %30 = load i32, ptr %12, align 4
  %31 = sext i32 %30 to i128
  %32 = sub nsw i128 %29, %31
  %33 = load i32, ptr %13, align 4
  %34 = sext i32 %33 to i128
  %35 = add nsw i128 %32, %34
  %36 = load i32, ptr %14, align 4
  %37 = sext i32 %36 to i128
  %38 = sub nsw i128 %35, %37
  store i128 %38, ptr %9, align 16
  %39 = load { i64, i64 }, ptr %9, align 16
  ret { i64, i64 } %39
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local double @va(ptr noundef %0, ...) #0 {
  %2 = alloca ptr, align 8
  %3 = alloca [1 x %struct.__va_list_tag], align 16
  %4 = alloca [1 x %struct.__va_list_tag], align 16
  %5 = alloca double, align 8
  %6 = alloca %struct.s2, align 8
  %7 = alloca %struct.s2, align 8
  %8 = alloca %struct.big, align 8
  store ptr %0, ptr %2, align 8
  %9 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %3, i64 0, i64 0
  call void @llvm.va_start(ptr %9)
  %10 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %4, i64 0, i64 0
  %11 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %3, i64 0, i64 0
  call void @llvm.va_copy(ptr %10, ptr %11)
  store double 0.000000e+00, ptr %5, align 8
  br label %12

12:                                               ; preds = %157, %1
  %13 = load ptr, ptr %2, align 8
  %14 = load i8, ptr %13, align 1
  %15 = icmp ne i8 %14, 0
  br i1 %15, label %16, label %160

16:                                               ; preds = %12
  %17 = load ptr, ptr %2, align 8
  %18 = load i8, ptr %17, align 1
  %19 = sext i8 %18 to i32
  switch i32 %19, label %156 [
    i32 105, label %20
    i32 108, label %40
    i32 100, label %60
    i32 76, label %79
    i32 115, label %91
    i32 98, label %112
    i32 66, label %145
  ]

20:                                               ; preds = %16
  %21 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %3, i64 0, i64 0
  %22 = getelementptr inbounds %struct.__va_list_tag, ptr %21, i32 0, i32 0
  %23 = load i32, ptr %22, align 16
  %24 = icmp ule i32 %23, 40
  br i1 %24, label %25, label %30

25:                                               ; preds = %20
  %26 = getelementptr inbounds %struct.__va_list_tag, ptr %21, i32 0, i32 3
  %27 = load ptr, ptr %26, align 16
  %28 = getelementptr i8, ptr %27, i32 %23
  %29 = add i32 %23, 8
  store i32 %29, ptr %22, align 16
  br label %34

30:                                               ; preds = %20
  %31 = getelementptr inbounds %struct.__va_list_tag, ptr %21, i32 0, i32 2
  %32 = load ptr, ptr %31, align 8
  %33 = getelementptr i8, ptr %32, i32 8
  store ptr %33, ptr %31, align 8
  br label %34

34:                                               ; preds = %30, %25
  %35 = phi ptr [ %28, %25 ], [ %32, %30 ]
  %36 = load i32, ptr %35, align 4
  %37 = sitofp i32 %36 to double
  %38 = load double, ptr %5, align 8
  %39 = fadd double %38, %37
  store double %39, ptr %5, align 8
  br label %156

40:                                               ; preds = %16
  %41 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %3, i64 0, i64 0
  %42 = getelementptr inbounds %struct.__va_list_tag, ptr %41, i32 0, i32 0
  %43 = load i32, ptr %42, align 16
  %44 = icmp ule i32 %43, 40
  br i1 %44, label %45, label %50

45:                                               ; preds = %40
  %46 = getelementptr inbounds %struct.__va_list_tag, ptr %41, i32 0, i32 3
  %47 = load ptr, ptr %46, align 16
  %48 = getelementptr i8, ptr %47, i32 %43
  %49 = add i32 %43, 8
  store i32 %49, ptr %42, align 16
  br label %54

50:                                               ; preds = %40
  %51 = getelementptr inbounds %struct.__va_list_tag, ptr %41, i32 0, i32 2
  %52 = load ptr, ptr %51, align 8
  %53 = getelementptr i8, ptr %52, i32 8
  store ptr %53, ptr %51, align 8
  br label %54

54:                                               ; preds = %50, %45
  %55 = phi ptr [ %48, %45 ], [ %52, %50 ]
  %56 = load i64, ptr %55, align 8
  %57 = sitofp i64 %56 to double
  %58 = load double, ptr %5, align 8
  %59 = fadd double %58, %57
  store double %59, ptr %5, align 8
  br label %156

60:                                               ; preds = %16
  %61 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %3, i64 0, i64 0
  %62 = getelementptr inbounds %struct.__va_list_tag, ptr %61, i32 0, i32 1
  %63 = load i32, ptr %62, align 4
  %64 = icmp ule i32 %63, 160
  br i1 %64, label %65, label %70

65:                                               ; preds = %60
  %66 = getelementptr inbounds %struct.__va_list_tag, ptr %61, i32 0, i32 3
  %67 = load ptr, ptr %66, align 16
  %68 = getelementptr i8, ptr %67, i32 %63
  %69 = add i32 %63, 16
  store i32 %69, ptr %62, align 4
  br label %74

70:                                               ; preds = %60
  %71 = getelementptr inbounds %struct.__va_list_tag, ptr %61, i32 0, i32 2
  %72 = load ptr, ptr %71, align 8
  %73 = getelementptr i8, ptr %72, i32 8
  store ptr %73, ptr %71, align 8
  br label %74

74:                                               ; preds = %70, %65
  %75 = phi ptr [ %68, %65 ], [ %72, %70 ]
  %76 = load double, ptr %75, align 8
  %77 = load double, ptr %5, align 8
  %78 = fadd double %77, %76
  store double %78, ptr %5, align 8
  br label %156

79:                                               ; preds = %16
  %80 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %3, i64 0, i64 0
  %81 = getelementptr inbounds %struct.__va_list_tag, ptr %80, i32 0, i32 2
  %82 = load ptr, ptr %81, align 8
  %83 = getelementptr inbounds i8, ptr %82, i32 15
  %84 = call ptr @llvm.ptrmask.p0.i64(ptr %83, i64 -16)
  %85 = getelementptr i8, ptr %84, i32 16
  store ptr %85, ptr %81, align 8
  %86 = load x86_fp80, ptr %84, align 16
  %87 = load double, ptr %5, align 8
  %88 = fpext double %87 to x86_fp80
  %89 = fadd x86_fp80 %88, %86
  %90 = fptrunc x86_fp80 %89 to double
  store double %90, ptr %5, align 8
  br label %156

91:                                               ; preds = %16
  %92 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %3, i64 0, i64 0
  %93 = getelementptr inbounds %struct.__va_list_tag, ptr %92, i32 0, i32 0
  %94 = load i32, ptr %93, align 16
  %95 = icmp ule i32 %94, 40
  br i1 %95, label %96, label %101

96:                                               ; preds = %91
  %97 = getelementptr inbounds %struct.__va_list_tag, ptr %92, i32 0, i32 3
  %98 = load ptr, ptr %97, align 16
  %99 = getelementptr i8, ptr %98, i32 %94
  %100 = add i32 %94, 8
  store i32 %100, ptr %93, align 16
  br label %105

101:                                              ; preds = %91
  %102 = getelementptr inbounds %struct.__va_list_tag, ptr %92, i32 0, i32 2
  %103 = load ptr, ptr %102, align 8
  %104 = getelementptr i8, ptr %103, i32 8
  store ptr %104, ptr %102, align 8
  br label %105

105:                                              ; preds = %101, %96
  %106 = phi ptr [ %99, %96 ], [ %103, %101 ]
  %107 = load ptr, ptr %106, align 8
  %108 = call i64 @strlen(ptr noundef %107) #8
  %109 = uitofp i64 %108 to double
  %110 = load double, ptr %5, align 8
  %111 = fadd double %110, %109
  store double %111, ptr %5, align 8
  br label %156

112:                                              ; preds = %16
  %113 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %3, i64 0, i64 0
  %114 = getelementptr inbounds %struct.__va_list_tag, ptr %113, i32 0, i32 0
  %115 = load i32, ptr %114, align 16
  %116 = icmp ule i32 %115, 40
  %117 = getelementptr inbounds %struct.__va_list_tag, ptr %113, i32 0, i32 1
  %118 = load i32, ptr %117, align 4
  %119 = icmp ule i32 %118, 160
  %120 = and i1 %116, %119
  br i1 %120, label %121, label %132

121:                                              ; preds = %112
  %122 = getelementptr inbounds %struct.__va_list_tag, ptr %113, i32 0, i32 3
  %123 = load ptr, ptr %122, align 16
  %124 = getelementptr i8, ptr %123, i32 %115
  %125 = getelementptr i8, ptr %123, i32 %118
  %126 = load i64, ptr %124, align 8
  %127 = getelementptr inbounds { i64, double }, ptr %7, i32 0, i32 0
  store i64 %126, ptr %127, align 8
  %128 = load double, ptr %125, align 8
  %129 = getelementptr inbounds { i64, double }, ptr %7, i32 0, i32 1
  store double %128, ptr %129, align 8
  %130 = add i32 %115, 8
  store i32 %130, ptr %114, align 16
  %131 = add i32 %118, 16
  store i32 %131, ptr %117, align 4
  br label %136

132:                                              ; preds = %112
  %133 = getelementptr inbounds %struct.__va_list_tag, ptr %113, i32 0, i32 2
  %134 = load ptr, ptr %133, align 8
  %135 = getelementptr i8, ptr %134, i32 16
  store ptr %135, ptr %133, align 8
  br label %136

136:                                              ; preds = %132, %121
  %137 = phi ptr [ %7, %121 ], [ %134, %132 ]
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %6, ptr align 8 %137, i64 16, i1 false)
  %138 = getelementptr inbounds %struct.s2, ptr %6, i32 0, i32 0
  %139 = load i64, ptr %138, align 8
  %140 = sitofp i64 %139 to double
  %141 = getelementptr inbounds %struct.s2, ptr %6, i32 0, i32 1
  %142 = load double, ptr %141, align 8
  %143 = load double, ptr %5, align 8
  %144 = call double @llvm.fmuladd.f64(double %140, double %142, double %143)
  store double %144, ptr %5, align 8
  br label %156

145:                                              ; preds = %16
  %146 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %3, i64 0, i64 0
  %147 = getelementptr inbounds %struct.__va_list_tag, ptr %146, i32 0, i32 2
  %148 = load ptr, ptr %147, align 8
  %149 = getelementptr i8, ptr %148, i32 72
  store ptr %149, ptr %147, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %8, ptr align 8 %148, i64 72, i1 false)
  %150 = getelementptr inbounds %struct.big, ptr %8, i32 0, i32 0
  %151 = getelementptr inbounds [9 x i64], ptr %150, i64 0, i64 7
  %152 = load i64, ptr %151, align 8
  %153 = sitofp i64 %152 to double
  %154 = load double, ptr %5, align 8
  %155 = fadd double %154, %153
  store double %155, ptr %5, align 8
  br label %156

156:                                              ; preds = %16, %145, %136, %105, %79, %74, %54, %34
  br label %157

157:                                              ; preds = %156
  %158 = load ptr, ptr %2, align 8
  %159 = getelementptr inbounds i8, ptr %158, i32 1
  store ptr %159, ptr %2, align 8
  br label %12, !llvm.loop !6

160:                                              ; preds = %12
  %161 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %3, i64 0, i64 0
  call void @llvm.va_end(ptr %161)
  %162 = load double, ptr %5, align 8
  %163 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %4, i64 0, i64 0
  %164 = getelementptr inbounds %struct.__va_list_tag, ptr %163, i32 0, i32 0
  %165 = load i32, ptr %164, align 16
  %166 = icmp ule i32 %165, 40
  br i1 %166, label %167, label %172

167:                                              ; preds = %160
  %168 = getelementptr inbounds %struct.__va_list_tag, ptr %163, i32 0, i32 3
  %169 = load ptr, ptr %168, align 16
  %170 = getelementptr i8, ptr %169, i32 %165
  %171 = add i32 %165, 8
  store i32 %171, ptr %164, align 16
  br label %176

172:                                              ; preds = %160
  %173 = getelementptr inbounds %struct.__va_list_tag, ptr %163, i32 0, i32 2
  %174 = load ptr, ptr %173, align 8
  %175 = getelementptr i8, ptr %174, i32 8
  store ptr %175, ptr %173, align 8
  br label %176

176:                                              ; preds = %172, %167
  %177 = phi ptr [ %170, %167 ], [ %174, %172 ]
  %178 = load i32, ptr %177, align 4
  %179 = sitofp i32 %178 to double
  %180 = call double @llvm.fmuladd.f64(double %162, double 1.000000e+03, double %179)
  store double %180, ptr %5, align 8
  %181 = getelementptr inbounds [1 x %struct.__va_list_tag], ptr %4, i64 0, i64 0
  call void @llvm.va_end(ptr %181)
  %182 = load double, ptr %5, align 8
  ret double %182
}

; Function Attrs: nocallback nofree nosync nounwind willreturn
declare void @llvm.va_start(ptr) #2

; Function Attrs: nocallback nofree nosync nounwind willreturn
declare void @llvm.va_copy(ptr, ptr) #2

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare ptr @llvm.ptrmask.p0.i64(ptr, i64) #3

; Function Attrs: nounwind willreturn memory(read)
declare i64 @strlen(ptr noundef) #4

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare double @llvm.fmuladd.f64(double, double, double) #3

; Function Attrs: nocallback nofree nosync nounwind willreturn
declare void @llvm.va_end(ptr) #2

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i64 @fib(i32 noundef %0) #0 {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
  %3 = load i32, ptr %2, align 4
  %4 = icmp slt i32 %3, 2
  br i1 %4, label %5, label %8

5:                                                ; preds = %1
  %6 = load i32, ptr %2, align 4
  %7 = sext i32 %6 to i64
  br label %16

8:                                                ; preds = %1
  %9 = load i32, ptr %2, align 4
  %10 = sub nsw i32 %9, 1
  %11 = call i64 @fib(i32 noundef %10)
  %12 = load i32, ptr %2, align 4
  %13 = sub nsw i32 %12, 2
  %14 = call i64 @fib(i32 noundef %13)
  %15 = add nsw i64 %11, %14
  br label %16

16:                                               ; preds = %8, %5
  %17 = phi i64 [ %7, %5 ], [ %15, %8 ]
  ret i64 %17
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @dyn(i32 noundef %0) #0 {
  %2 = alloca i32, align 4
  %3 = alloca ptr, align 8
  %4 = alloca i64, align 8
  %5 = alloca ptr, align 8
  %6 = alloca i32, align 4
  %7 = alloca i32, align 4
  %8 = alloca i32, align 4
  %9 = alloca ptr, align 8
  %10 = alloca i64, align 8
  store i32 %0, ptr %2, align 4
  %11 = load i32, ptr %2, align 4
  %12 = zext i32 %11 to i64
  %13 = call ptr @llvm.stacksave.p0()
  store ptr %13, ptr %3, align 8
  %14 = alloca i32, i64 %12, align 16
  store i64 %12, ptr %4, align 8
  %15 = load i32, ptr %2, align 4
  %16 = mul nsw i32 %15, 3
  %17 = add nsw i32 %16, 1
  %18 = sext i32 %17 to i64
  %19 = alloca i8, i64 %18, align 16
  store ptr %19, ptr %5, align 8
  %20 = load ptr, ptr %5, align 8
  %21 = load i32, ptr %2, align 4
  %22 = mul nsw i32 %21, 3
  %23 = sext i32 %22 to i64
  call void @llvm.memset.p0.i64(ptr align 1 %20, i8 120, i64 %23, i1 false)
  %24 = load ptr, ptr %5, align 8
  %25 = load i32, ptr %2, align 4
  %26 = mul nsw i32 %25, 3
  %27 = sext i32 %26 to i64
  %28 = getelementptr inbounds i8, ptr %24, i64 %27
  store i8 0, ptr %28, align 1
  store i32 0, ptr %6, align 4
  br label %29

29:                                               ; preds = %40, %1
  %30 = load i32, ptr %6, align 4
  %31 = load i32, ptr %2, align 4
  %32 = icmp slt i32 %30, %31
  br i1 %32, label %33, label %43

33:                                               ; preds = %29
  %34 = load i32, ptr %6, align 4
  %35 = load i32, ptr %6, align 4
  %36 = mul nsw i32 %34, %35
  %37 = load i32, ptr %6, align 4
  %38 = sext i32 %37 to i64
  %39 = getelementptr inbounds i32, ptr %14, i64 %38
  store i32 %36, ptr %39, align 4
  br label %40

40:                                               ; preds = %33
  %41 = load i32, ptr %6, align 4
  %42 = add nsw i32 %41, 1
  store i32 %42, ptr %6, align 4
  br label %29, !llvm.loop !8

43:                                               ; preds = %29
  store i32 0, ptr %7, align 4
  store i32 0, ptr %8, align 4
  br label %44

44:                                               ; preds = %95, %43
  %45 = load i32, ptr %8, align 4
  %46 = load i32, ptr %2, align 4
  %47 = icmp slt i32 %45, %46
  br i1 %47, label %48, label %98

48:                                               ; preds = %44
  %49 = load i32, ptr %8, align 4
  %50 = add nsw i32 %49, 1
  %51 = zext i32 %50 to i64
  %52 = call ptr @llvm.stacksave.p0()
  store ptr %52, ptr %9, align 8
  %53 = alloca i8, i64 %51, align 16
  store i64 %51, ptr %10, align 8
  %54 = load i32, ptr %8, align 4
  %55 = trunc i32 %54 to i8
  %56 = load i32, ptr %8, align 4
  %57 = sext i32 %56 to i64
  %58 = getelementptr inbounds i8, ptr %53, i64 %57
  store i8 %55, ptr %58, align 1
  %59 = load i32, ptr %8, align 4
  %60 = sext i32 %59 to i64
  %61 = getelementptr inbounds i32, ptr %14, i64 %60
  %62 = load i32, ptr %61, align 4
  %63 = load i32, ptr %8, align 4
  %64 = sext i32 %63 to i64
  %65 = getelementptr inbounds i8, ptr %53, i64 %64
  %66 = load i8, ptr %65, align 1
  %67 = sext i8 %66 to i32
  %68 = add nsw i32 %62, %67
  %69 = load ptr, ptr %5, align 8
  %70 = load i32, ptr %8, align 4
  %71 = sext i32 %70 to i64
  %72 = getelementptr inbounds i8, ptr %69, i64 %71
  %73 = load i8, ptr %72, align 1
  %74 = sext i8 %73 to i32
  %75 = add nsw i32 %68, %74
  %76 = load i32, ptr %7, align 4
  %77 = add nsw i32 %76, %75
  store i32 %77, ptr %7, align 4
  %78 = load i32, ptr %8, align 4
  %79 = load i32, ptr %8, align 4
  %80 = add nsw i32 %79, 1
  %81 = load i32, ptr %8, align 4
  %82 = add nsw i32 %81, 2
  %83 = load i32, ptr %8, align 4
  %84 = add nsw i32 %83, 3
  %85 = load i32, ptr %8, align 4
  %86 = add nsw i32 %85, 4
  %87 = load i32, ptr %8, align 4
  %88 = add nsw i32 %87, 5
  %89 = load i32, ptr %8, align 4
  %90 = add nsw i32 %89, 6
  %91 = load i32, ptr %8, align 4
  %92 = add nsw i32 %91, 7
  %93 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %78, i32 noundef %80, i32 noundef %82, i32 noundef %84, i32 noundef %86, i32 noundef %88, i32 noundef %90, i32 noundef %92)
  %94 = load ptr, ptr %9, align 8
  call void @llvm.stackrestore.p0(ptr %94)
  br label %95

95:                                               ; preds = %48
  %96 = load i32, ptr %8, align 4
  %97 = add nsw i32 %96, 1
  store i32 %97, ptr %8, align 4
  br label %44, !llvm.loop !9

98:                                               ; preds = %44
  %99 = load ptr, ptr %5, align 8
  %100 = call i32 (ptr, ...) @printf(ptr noundef @.str.1, ptr noundef %99)
  %101 = load i32, ptr %7, align 4
  %102 = load ptr, ptr %3, align 8
  call void @llvm.stackrestore.p0(ptr %102)
  ret i32 %101
}

; Function Attrs: nocallback nofree nosync nounwind willreturn
declare ptr @llvm.stacksave.p0() #2

; Function Attrs: nocallback nofree nounwind willreturn memory(argmem: write)
declare void @llvm.memset.p0.i64(ptr nocapture writeonly, i8, i64, i1 immarg) #5

declare i32 @printf(ptr noundef, ...) #6

; Function Attrs: nocallback nofree nosync nounwind willreturn
declare void @llvm.stackrestore.p0(ptr) #2

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @over() #0 {
  %1 = alloca [100 x i8], align 64
  %2 = alloca i32, align 128
  %3 = getelementptr inbounds [100 x i8], ptr %1, i64 0, i64 0
  call void @llvm.memset.p0.i64(ptr align 64 %3, i8 1, i64 100, i1 false)
  %4 = getelementptr inbounds [100 x i8], ptr %1, i64 0, i64 0
  %5 = ptrtoint ptr %4 to i64
  %6 = and i64 %5, 63
  %7 = ptrtoint ptr %2 to i64
  %8 = and i64 %7, 127
  %9 = add i64 %6, %8
  %10 = trunc i64 %9 to i32
  store i32 %10, ptr %2, align 128
  %11 = load i32, ptr %2, align 128
  %12 = getelementptr inbounds [100 x i8], ptr %1, i64 0, i64 50
  %13 = load i8, ptr %12, align 2
  %14 = sext i8 %13 to i32
  %15 = add nsw i32 %11, %14
  ret i32 %15
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @tl(i32 noundef %0) #0 {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
  %3 = load i32, ptr %2, align 4
  %4 = call align 4 ptr @llvm.threadlocal.address.p0(ptr align 4 @tls)
  %5 = load i32, ptr %4, align 4
  %6 = add nsw i32 %5, %3
  store i32 %6, ptr %4, align 4
  %7 = load i32, ptr %2, align 4
  %8 = sext i32 %7 to i64
  %9 = call align 8 ptr @llvm.threadlocal.address.p0(ptr align 8 @tls2)
  %10 = load i64, ptr %9, align 8
  %11 = mul nsw i64 %10, %8
  store i64 %11, ptr %9, align 8
  %12 = load i32, ptr %2, align 4
  %13 = call align 4 ptr @llvm.threadlocal.address.p0(ptr align 4 @errno_like)
  store i32 %12, ptr %13, align 4
  %14 = call align 4 ptr @llvm.threadlocal.address.p0(ptr align 4 @tls)
  %15 = load i32, ptr %14, align 4
  %16 = sext i32 %15 to i64
  %17 = call align 8 ptr @llvm.threadlocal.address.p0(ptr align 8 @tls2)
  %18 = load i64, ptr %17, align 8
  %19 = add nsw i64 %16, %18
  %20 = call align 4 ptr @llvm.threadlocal.address.p0(ptr align 4 @errno_like)
  %21 = load i32, ptr %20, align 4
  %22 = sext i32 %21 to i64
  %23 = add nsw i64 %19, %22
  %24 = trunc i64 %23 to i32
  ret i32 %24
}

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare nonnull ptr @llvm.threadlocal.address.p0(ptr nonnull) #3

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @a1(i32 noundef %0) #0 {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
  %3 = load i32, ptr %2, align 4
  %4 = add nsw i32 %3, 1
  ret i32 %4
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @a2(i32 noundef %0) #0 {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
  %3 = load i32, ptr %2, align 4
  %4 = mul nsw i32 %3, 2
  ret i32 %4
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @cmp(ptr noundef %0, ptr noundef %1) #0 {
  %3 = alloca ptr, align 8
  %4 = alloca ptr, align 8
  store ptr %0, ptr %3, align 8
  store ptr %1, ptr %4, align 8
  %5 = load ptr, ptr %3, align 8
  %6 = load i32, ptr %5, align 4
  %7 = load ptr, ptr %4, align 8
  %8 = load i32, ptr %7, align 4
  %9 = sub nsw i32 %6, %8
  ret i32 %9
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @go(i32 noundef %0) #0 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
  store i32 0, ptr %3, align 4
  %4 = load i32, ptr %2, align 4
  %5 = srem i32 %4, 3
  %6 = sext i32 %5 to i64
  %7 = getelementptr inbounds [3 x ptr], ptr @go.l, i64 0, i64 %6
  %8 = load ptr, ptr %7, align 8
  br label %30

9:                                                ; preds = %30
  %10 = load i32, ptr %3, align 4
  %11 = add nsw i32 %10, 1
  store i32 %11, ptr %3, align 4
  br label %12

12:                                               ; preds = %9, %30
  %13 = load i32, ptr %3, align 4
  %14 = add nsw i32 %13, 10
  store i32 %14, ptr %3, align 4
  br label %15

15:                                               ; preds = %12, %30
  %16 = load i32, ptr %3, align 4
  %17 = add nsw i32 %16, 100
  store i32 %17, ptr %3, align 4
  %18 = load i32, ptr %2, align 4
  %19 = icmp sgt i32 %18, 5
  br i1 %19, label %20, label %28

20:                                               ; preds = %15
  %21 = load i32, ptr %2, align 4
  %22 = sub nsw i32 %21, 4
  store i32 %22, ptr %2, align 4
  %23 = load i32, ptr %2, align 4
  %24 = srem i32 %23, 3
  %25 = sext i32 %24 to i64
  %26 = getelementptr inbounds [3 x ptr], ptr @go.l, i64 0, i64 %25
  %27 = load ptr, ptr %26, align 8
  br label %30

28:                                               ; preds = %15
  %29 = load i32, ptr %3, align 4
  ret i32 %29

30:                                               ; preds = %20, %1
  %31 = phi ptr [ %8, %1 ], [ %27, %20 ]
  indirectbr ptr %31, [label %9, label %12, label %15]
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @main() #0 {
  %1 = alloca i32, align 4
  %2 = alloca %struct.s1, align 4
  %3 = alloca %struct.s1, align 4
  %4 = alloca %struct.s2, align 8
  %5 = alloca %struct.s2, align 8
  %6 = alloca %struct.s2, align 8
  %7 = alloca %struct.s3, align 8
  %8 = alloca %struct.s3, align 8
  %9 = alloca %struct.s3, align 8
  %10 = alloca %struct.s4, align 4
  %11 = alloca %struct.s4, align 4
  %12 = alloca %struct.big, align 8
  %13 = alloca %struct.big, align 8
  %14 = alloca i32, align 4
  %15 = alloca %struct.big, align 8
  %16 = alloca %struct.ch, align 1
  %17 = alloca %struct.ch, align 1
  %18 = alloca i56, align 8
  %19 = alloca i56, align 8
  %20 = alloca %struct.ld, align 16
  %21 = alloca %struct.ld, align 16
  %22 = alloca %struct.mix, align 8
  %23 = alloca %struct.mix, align 8
  %24 = alloca i128, align 16
  %25 = alloca i128, align 16
  %26 = alloca i32, align 4
  %27 = alloca [20 x i32], align 16
  %28 = alloca i32, align 4
  %29 = alloca i32, align 4
  %30 = alloca i32, align 4
  %31 = alloca [4 x [4 x double]], align 16
  %32 = alloca double, align 8
  %33 = alloca i32, align 4
  %34 = alloca i32, align 4
  %35 = alloca i32, align 4
  %36 = alloca i32, align 4
  %37 = alloca i32, align 4
  %38 = alloca [300 x i8], align 16
  %39 = alloca i32, align 4
  %40 = alloca i32, align 4
  store i32 0, ptr %1, align 4
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %2, ptr align 4 @__const.main.a, i64 4, i1 false)
  %41 = getelementptr inbounds %struct.s1, ptr %2, i32 0, i32 0
  %42 = load i32, ptr %41, align 4
  %43 = call i32 @f1(i32 %42, i32 noundef 4)
  %44 = getelementptr inbounds %struct.s1, ptr %3, i32 0, i32 0
  store i32 %43, ptr %44, align 4
  %45 = getelementptr inbounds %struct.s1, ptr %3, i32 0, i32 0
  %46 = load i32, ptr %45, align 4
  %47 = call i32 (ptr, ...) @printf(ptr noundef @.str.5, i32 noundef %46)
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %4, ptr align 8 @__const.main.b, i64 16, i1 false)
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %5, ptr align 8 @__const.main.c, i64 16, i1 false)
  %48 = getelementptr inbounds { i64, double }, ptr %4, i32 0, i32 0
  %49 = load i64, ptr %48, align 8
  %50 = getelementptr inbounds { i64, double }, ptr %4, i32 0, i32 1
  %51 = load double, ptr %50, align 8
  %52 = getelementptr inbounds { i64, double }, ptr %5, i32 0, i32 0
  %53 = load i64, ptr %52, align 8
  %54 = getelementptr inbounds { i64, double }, ptr %5, i32 0, i32 1
  %55 = load double, ptr %54, align 8
  %56 = call { i64, double } @f2(i64 %49, double %51, i64 %53, double %55)
  %57 = getelementptr inbounds { i64, double }, ptr %6, i32 0, i32 0
  %58 = extractvalue { i64, double } %56, 0
  store i64 %58, ptr %57, align 8
  %59 = getelementptr inbounds { i64, double }, ptr %6, i32 0, i32 1
  %60 = extractvalue { i64, double } %56, 1
  store double %60, ptr %59, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %4, ptr align 8 %6, i64 16, i1 false)
  %61 = getelementptr inbounds %struct.s2, ptr %4, i32 0, i32 0
  %62 = load i64, ptr %61, align 8
  %63 = getelementptr inbounds %struct.s2, ptr %4, i32 0, i32 1
  %64 = load double, ptr %63, align 8
  %65 = call i32 (ptr, ...) @printf(ptr noundef @.str.6, i64 noundef %62, double noundef %64)
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %7, ptr align 8 @__const.main.d, i64 16, i1 false)
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %8, ptr align 8 @__const.main.e, i64 16, i1 false)
  %66 = getelementptr inbounds { double, double }, ptr %7, i32 0, i32 0
  %67 = load double, ptr %66, align 8
  %68 = getelementptr inbounds { double, double }, ptr %7, i32 0, i32 1
  %69 = load double, ptr %68, align 8
  %70 = getelementptr inbounds { double, double }, ptr %8, i32 0, i32 0
  %71 = load double, ptr %70, align 8
  %72 = getelementptr inbounds { double, double }, ptr %8, i32 0, i32 1
  %73 = load double, ptr %72, align 8
  %74 = call { double, double } @f3(double %67, double %69, double %71, double %73)
  %75 = getelementptr inbounds { double, double }, ptr %9, i32 0, i32 0
  %76 = extractvalue { double, double } %74, 0
  store double %76, ptr %75, align 8
  %77 = getelementptr inbounds { double, double }, ptr %9, i32 0, i32 1
  %78 = extractvalue { double, double } %74, 1
  store double %78, ptr %77, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %7, ptr align 8 %9, i64 16, i1 false)
  %79 = getelementptr inbounds %struct.s3, ptr %7, i32 0, i32 0
  %80 = load double, ptr %79, align 8
  %81 = getelementptr inbounds %struct.s3, ptr %7, i32 0, i32 1
  %82 = load double, ptr %81, align 8
  %83 = call i32 (ptr, ...) @printf(ptr noundef @.str.7, double noundef %80, double noundef %82)
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %10, ptr align 4 @__const.main.g, i64 16, i1 false)
  %84 = getelementptr inbounds { i64, i64 }, ptr %10, i32 0, i32 0
  %85 = load i64, ptr %84, align 4
  %86 = getelementptr inbounds { i64, i64 }, ptr %10, i32 0, i32 1
  %87 = load i64, ptr %86, align 4
  %88 = call { i64, i64 } @f4(i64 %85, i64 %87)
  %89 = getelementptr inbounds { i64, i64 }, ptr %11, i32 0, i32 0
  %90 = extractvalue { i64, i64 } %88, 0
  store i64 %90, ptr %89, align 4
  %91 = getelementptr inbounds { i64, i64 }, ptr %11, i32 0, i32 1
  %92 = extractvalue { i64, i64 } %88, 1
  store i64 %92, ptr %91, align 4
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %10, ptr align 4 %11, i64 16, i1 false)
  %93 = getelementptr inbounds %struct.s4, ptr %10, i32 0, i32 0
  %94 = load i32, ptr %93, align 4
  %95 = getelementptr inbounds %struct.s4, ptr %10, i32 0, i32 1
  %96 = load i32, ptr %95, align 4
  %97 = getelementptr inbounds %struct.s4, ptr %10, i32 0, i32 2
  %98 = load i32, ptr %97, align 4
  %99 = getelementptr inbounds %struct.s4, ptr %10, i32 0, i32 3
  %100 = load float, ptr %99, align 4
  %101 = fpext float %100 to double
  %102 = call i32 (ptr, ...) @printf(ptr noundef @.str.8, i32 noundef %94, i32 noundef %96, i32 noundef %98, double noundef %101)
  store i32 0, ptr %14, align 4
  br label %103

103:                                              ; preds = %120, %0
  %104 = load i32, ptr %14, align 4
  %105 = icmp slt i32 %104, 9
  br i1 %105, label %106, label %123

106:                                              ; preds = %103
  %107 = load i32, ptr %14, align 4
  %108 = sext i32 %107 to i64
  %109 = getelementptr inbounds %struct.big, ptr %12, i32 0, i32 0
  %110 = load i32, ptr %14, align 4
  %111 = sext i32 %110 to i64
  %112 = getelementptr inbounds [9 x i64], ptr %109, i64 0, i64 %111
  store i64 %108, ptr %112, align 8
  %113 = load i32, ptr %14, align 4
  %114 = mul nsw i32 %113, 100
  %115 = sext i32 %114 to i64
  %116 = getelementptr inbounds %struct.big, ptr %13, i32 0, i32 0
  %117 = load i32, ptr %14, align 4
  %118 = sext i32 %117 to i64
  %119 = getelementptr inbounds [9 x i64], ptr %116, i64 0, i64 %118
  store i64 %115, ptr %119, align 8
  br label %120

120:                                              ; preds = %106
  %121 = load i32, ptr %14, align 4
  %122 = add nsw i32 %121, 1
  store i32 %122, ptr %14, align 4
  br label %103, !llvm.loop !10

123:                                              ; preds = %103
  call void @f5(ptr dead_on_unwind writable sret(%struct.big) align 8 %15, ptr noundef byval(%struct.big) align 8 %12, i32 noundef 2, ptr noundef byval(%struct.big) align 8 %13)
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %12, ptr align 8 %15, i64 72, i1 false)
  %124 = getelementptr inbounds %struct.big, ptr %12, i32 0, i32 0
  %125 = getelementptr inbounds [9 x i64], ptr %124, i64 0, i64 2
  %126 = load i64, ptr %125, align 8
  %127 = getelementptr inbounds %struct.big, ptr %12, i32 0, i32 0
  %128 = getelementptr inbounds [9 x i64], ptr %127, i64 0, i64 8
  %129 = load i64, ptr %128, align 8
  %130 = call i32 (ptr, ...) @printf(ptr noundef @.str.9, i64 noundef %126, i64 noundef %129)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %16, ptr align 1 @__const.main.j, i64 7, i1 false)
  %131 = getelementptr inbounds %struct.ch, ptr %16, i32 0, i32 0
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %18, ptr align 1 %131, i64 7, i1 false)
  %132 = load i56, ptr %18, align 8
  %133 = call i56 @f6(i56 %132)
  %134 = getelementptr inbounds %struct.ch, ptr %17, i32 0, i32 0
  store i56 %133, ptr %19, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %134, ptr align 8 %19, i64 7, i1 false)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %16, ptr align 1 %17, i64 7, i1 false)
  %135 = getelementptr inbounds %struct.ch, ptr %16, i32 0, i32 0
  %136 = getelementptr inbounds [7 x i8], ptr %135, i64 0, i64 3
  %137 = load i8, ptr %136, align 1
  %138 = sext i8 %137 to i32
  %139 = call i32 (ptr, ...) @printf(ptr noundef @.str.5, i32 noundef %138)
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %20, ptr align 16 @__const.main.l, i64 16, i1 false)
  %140 = call x86_fp80 @f7(ptr noundef byval(%struct.ld) align 16 %20)
  store x86_fp80 %140, ptr %21, align 16
  %141 = getelementptr inbounds %struct.ld, ptr %21, i32 0, i32 0
  %142 = load x86_fp80, ptr %141, align 16
  %143 = call i32 (ptr, ...) @printf(ptr noundef @.str.10, x86_fp80 noundef %142)
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %22, ptr align 8 @__const.main.m, i64 32, i1 false)
  call void @f8(ptr dead_on_unwind writable sret(%struct.mix) align 8 %23, i32 noundef 5, ptr noundef byval(%struct.mix) align 8 %22, i32 noundef 6)
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %22, ptr align 8 %23, i64 32, i1 false)
  %144 = getelementptr inbounds %struct.mix, ptr %22, i32 0, i32 0
  %145 = load i8, ptr %144, align 8
  %146 = sext i8 %145 to i32
  %147 = getelementptr inbounds %struct.mix, ptr %22, i32 0, i32 1
  %148 = getelementptr inbounds %struct.s3, ptr %147, i32 0, i32 0
  %149 = load double, ptr %148, align 8
  %150 = getelementptr inbounds %struct.mix, ptr %22, i32 0, i32 1
  %151 = getelementptr inbounds %struct.s3, ptr %150, i32 0, i32 1
  %152 = load double, ptr %151, align 8
  %153 = getelementptr inbounds %struct.mix, ptr %22, i32 0, i32 2
  %154 = load i16, ptr %153, align 8
  %155 = sext i16 %154 to i32
  %156 = call i32 (ptr, ...) @printf(ptr noundef @.str.11, i32 noundef %146, double noundef %149, double noundef %152, i32 noundef %155)
  %157 = call { i64, i64 } @i128(i32 noundef 1, i32 noundef 2, i32 noundef 3, i32 noundef 4, i32 noundef 5, i128 noundef 8264141345021879123977, i64 noundef 11, i128 noundef -13)
  %158 = getelementptr inbounds { i64, i64 }, ptr %25, i32 0, i32 0
  %159 = extractvalue { i64, i64 } %157, 0
  store i64 %159, ptr %158, align 16
  %160 = getelementptr inbounds { i64, i64 }, ptr %25, i32 0, i32 1
  %161 = extractvalue { i64, i64 } %157, 1
  store i64 %161, ptr %160, align 8
  %162 = load i128, ptr %25, align 16
  store i128 %162, ptr %24, align 16
  %163 = load i128, ptr %24, align 16
  %164 = ashr i128 %163, 64
  %165 = trunc i128 %164 to i64
  %166 = load i128, ptr %24, align 16
  %167 = trunc i128 %166 to i64
  %168 = call i32 (ptr, ...) @printf(ptr noundef @.str.12, i64 noundef %165, i64 noundef %167)
  %169 = call double (ptr, ...) @va(ptr noundef @.str.14, i32 noundef 1, i32 noundef 2, i32 noundef 3, i32 noundef 4, i32 noundef 5, i32 noundef 6, i32 noundef 7, double noundef 1.000000e+00, double noundef 2.000000e+00, double noundef 3.000000e+00, double noundef 4.000000e+00, double noundef 5.000000e+00, double noundef 6.000000e+00, double noundef 7.000000e+00, double noundef 8.000000e+00, double noundef 9.000000e+00, i64 noundef 10, x86_fp80 noundef 0xK4000A000000000000000, ptr noundef @.str.15, ptr noundef byval(%struct.s2) align 8 %4, ptr noundef byval(%struct.big) align 8 %12, i32 noundef 3)
  %170 = call i32 (ptr, ...) @printf(ptr noundef @.str.13, double noundef %169)
  %171 = call i64 @fib(i32 noundef 20)
  %172 = call i32 @dyn(i32 noundef 5)
  %173 = call i32 @over()
  %174 = call i32 @tl(i32 noundef 3)
  %175 = call i32 @tl(i32 noundef 4)
  %176 = call i32 (ptr, ...) @printf(ptr noundef @.str.16, i64 noundef %171, i32 noundef %172, i32 noundef %173, i32 noundef %174, i32 noundef %175)
  store i32 0, ptr %26, align 4
  br label %177

177:                                              ; preds = %187, %123
  %178 = load i32, ptr %26, align 4
  %179 = icmp slt i32 %178, 3
  br i1 %179, label %180, label %190

180:                                              ; preds = %177
  %181 = load i32, ptr %26, align 4
  %182 = sext i32 %181 to i64
  %183 = getelementptr inbounds [3 x ptr], ptr @tab, i64 0, i64 %182
  %184 = load ptr, ptr %183, align 8
  %185 = call i32 %184(i32 noundef 10)
  %186 = call i32 (ptr, ...) @printf(ptr noundef @.str.17, i32 noundef %185)
  br label %187

187:                                              ; preds = %180
  %188 = load i32, ptr %26, align 4
  %189 = add nsw i32 %188, 1
  store i32 %189, ptr %26, align 4
  br label %177, !llvm.loop !11

190:                                              ; preds = %177
  call void @srand(i32 noundef 3) #9
  store i32 0, ptr %28, align 4
  br label %191

191:                                              ; preds = %200, %190
  %192 = load i32, ptr %28, align 4
  %193 = icmp slt i32 %192, 20
  br i1 %193, label %194, label %203

194:                                              ; preds = %191
  %195 = call i32 @rand() #9
  %196 = srem i32 %195, 100
  %197 = load i32, ptr %28, align 4
  %198 = sext i32 %197 to i64
  %199 = getelementptr inbounds [20 x i32], ptr %27, i64 0, i64 %198
  store i32 %196, ptr %199, align 4
  br label %200

200:                                              ; preds = %194
  %201 = load i32, ptr %28, align 4
  %202 = add nsw i32 %201, 1
  store i32 %202, ptr %28, align 4
  br label %191, !llvm.loop !12

203:                                              ; preds = %191
  %204 = getelementptr inbounds [20 x i32], ptr %27, i64 0, i64 0
  call void @qsort(ptr noundef %204, i64 noundef 20, i64 noundef 4, ptr noundef @cmp)
  store i32 0, ptr %29, align 4
  br label %205

205:                                              ; preds = %214, %203
  %206 = load i32, ptr %29, align 4
  %207 = icmp slt i32 %206, 20
  br i1 %207, label %208, label %217

208:                                              ; preds = %205
  %209 = load i32, ptr %29, align 4
  %210 = sext i32 %209 to i64
  %211 = getelementptr inbounds [20 x i32], ptr %27, i64 0, i64 %210
  %212 = load i32, ptr %211, align 4
  %213 = call i32 (ptr, ...) @printf(ptr noundef @.str.17, i32 noundef %212)
  br label %214

214:                                              ; preds = %208
  %215 = load i32, ptr %29, align 4
  %216 = add nsw i32 %215, 1
  store i32 %216, ptr %29, align 4
  br label %205, !llvm.loop !13

217:                                              ; preds = %205
  store i32 0, ptr %30, align 4
  br label %218

218:                                              ; preds = %225, %217
  %219 = load i32, ptr %30, align 4
  %220 = icmp slt i32 %219, 12
  br i1 %220, label %221, label %228

221:                                              ; preds = %218
  %222 = load i32, ptr %30, align 4
  %223 = call i32 @go(i32 noundef %222)
  %224 = call i32 (ptr, ...) @printf(ptr noundef @.str.17, i32 noundef %223)
  br label %225

225:                                              ; preds = %221
  %226 = load i32, ptr %30, align 4
  %227 = add nsw i32 %226, 1
  store i32 %227, ptr %30, align 4
  br label %218, !llvm.loop !14

228:                                              ; preds = %218
  store i32 3, ptr getelementptr inbounds ([1000 x i32], ptr @zero, i64 0, i64 5), align 4
  %229 = load ptr, ptr getelementptr inbounds ([3 x ptr], ptr @names, i64 0, i64 1), align 8
  %230 = load i32, ptr getelementptr inbounds ([1000 x i32], ptr @zero, i64 0, i64 5), align 4
  %231 = load i32, ptr getelementptr inbounds ([1000 x i32], ptr @zero, i64 0, i64 6), align 8
  %232 = add nsw i32 %230, %231
  %233 = load i32, ptr getelementptr inbounds ([5 x i32], ptr @init, i64 0, i64 1), align 4
  %234 = load ptr, ptr getelementptr inbounds (%struct.anon, ptr @cst, i32 0, i32 1), align 8
  %235 = load i32, ptr %234, align 4
  %236 = load i16, ptr getelementptr inbounds (%struct.anon, ptr @cst, i32 0, i32 2), align 8
  %237 = sext i16 %236 to i32
  %238 = load ptr, ptr getelementptr inbounds (%struct.anon, ptr @cst, i32 0, i32 3), align 8
  %239 = call i32 (ptr, ...) @printf(ptr noundef @.str.18, ptr noundef %229, i32 noundef %232, i32 noundef %233, i32 noundef %235, i32 noundef %237, ptr noundef %238)
  store double 0.000000e+00, ptr %32, align 8
  store i32 0, ptr %33, align 4
  br label %240

240:                                              ; preds = %263, %228
  %241 = load i32, ptr %33, align 4
  %242 = icmp slt i32 %241, 4
  br i1 %242, label %243, label %266

243:                                              ; preds = %240
  store i32 0, ptr %34, align 4
  br label %244

244:                                              ; preds = %259, %243
  %245 = load i32, ptr %34, align 4
  %246 = icmp slt i32 %245, 4
  br i1 %246, label %247, label %262

247:                                              ; preds = %244
  %248 = load i32, ptr %33, align 4
  %249 = load i32, ptr %34, align 4
  %250 = mul nsw i32 %248, %249
  %251 = sitofp i32 %250 to double
  %252 = fadd double %251, 5.000000e-01
  %253 = load i32, ptr %33, align 4
  %254 = sext i32 %253 to i64
  %255 = getelementptr inbounds [4 x [4 x double]], ptr %31, i64 0, i64 %254
  %256 = load i32, ptr %34, align 4
  %257 = sext i32 %256 to i64
  %258 = getelementptr inbounds [4 x double], ptr %255, i64 0, i64 %257
  store double %252, ptr %258, align 8
  br label %259

259:                                              ; preds = %247
  %260 = load i32, ptr %34, align 4
  %261 = add nsw i32 %260, 1
  store i32 %261, ptr %34, align 4
  br label %244, !llvm.loop !15

262:                                              ; preds = %244
  br label %263

263:                                              ; preds = %262
  %264 = load i32, ptr %33, align 4
  %265 = add nsw i32 %264, 1
  store i32 %265, ptr %33, align 4
  br label %240, !llvm.loop !16

266:                                              ; preds = %240
  store i32 0, ptr %35, align 4
  br label %267

267:                                              ; preds = %303, %266
  %268 = load i32, ptr %35, align 4
  %269 = icmp slt i32 %268, 4
  br i1 %269, label %270, label %306

270:                                              ; preds = %267
  store i32 0, ptr %36, align 4
  br label %271

271:                                              ; preds = %299, %270
  %272 = load i32, ptr %36, align 4
  %273 = icmp slt i32 %272, 4
  br i1 %273, label %274, label %302

274:                                              ; preds = %271
  store i32 0, ptr %37, align 4
  br label %275

275:                                              ; preds = %295, %274
  %276 = load i32, ptr %37, align 4
  %277 = icmp slt i32 %276, 4
  br i1 %277, label %278, label %298

278:                                              ; preds = %275
  %279 = load i32, ptr %35, align 4
  %280 = sext i32 %279 to i64
  %281 = getelementptr inbounds [4 x [4 x double]], ptr %31, i64 0, i64 %280
  %282 = load i32, ptr %37, align 4
  %283 = sext i32 %282 to i64
  %284 = getelementptr inbounds [4 x double], ptr %281, i64 0, i64 %283
  %285 = load double, ptr %284, align 8
  %286 = load i32, ptr %37, align 4
  %287 = sext i32 %286 to i64
  %288 = getelementptr inbounds [4 x [4 x double]], ptr %31, i64 0, i64 %287
  %289 = load i32, ptr %36, align 4
  %290 = sext i32 %289 to i64
  %291 = getelementptr inbounds [4 x double], ptr %288, i64 0, i64 %290
  %292 = load double, ptr %291, align 8
  %293 = load double, ptr %32, align 8
  %294 = call double @llvm.fmuladd.f64(double %285, double %292, double %293)
  store double %294, ptr %32, align 8
  br label %295

295:                                              ; preds = %278
  %296 = load i32, ptr %37, align 4
  %297 = add nsw i32 %296, 1
  store i32 %297, ptr %37, align 4
  br label %275, !llvm.loop !17

298:                                              ; preds = %275
  br label %299

299:                                              ; preds = %298
  %300 = load i32, ptr %36, align 4
  %301 = add nsw i32 %300, 1
  store i32 %301, ptr %36, align 4
  br label %271, !llvm.loop !18

302:                                              ; preds = %271
  br label %303

303:                                              ; preds = %302
  %304 = load i32, ptr %35, align 4
  %305 = add nsw i32 %304, 1
  store i32 %305, ptr %35, align 4
  br label %267, !llvm.loop !19

306:                                              ; preds = %267
  %307 = load double, ptr %32, align 8
  %308 = call i32 (ptr, ...) @printf(ptr noundef @.str.13, double noundef %307)
  %309 = getelementptr inbounds [300 x i8], ptr %38, i64 0, i64 0
  call void @llvm.memset.p0.i64(ptr align 16 %309, i8 7, i64 300, i1 false)
  %310 = getelementptr inbounds [300 x i8], ptr %38, i64 0, i64 0
  %311 = getelementptr inbounds i8, ptr %310, i64 3
  %312 = getelementptr inbounds [300 x i8], ptr %38, i64 0, i64 0
  %313 = getelementptr inbounds i8, ptr %312, i64 100
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %311, ptr align 1 %313, i64 150, i1 false)
  %314 = getelementptr inbounds [300 x i8], ptr %38, i64 0, i64 0
  %315 = getelementptr inbounds i8, ptr %314, i64 1
  %316 = getelementptr inbounds [300 x i8], ptr %38, i64 0, i64 0
  call void @llvm.memmove.p0.p0.i64(ptr align 1 %315, ptr align 16 %316, i64 200, i1 false)
  store i32 0, ptr %39, align 4
  store i32 0, ptr %40, align 4
  br label %317

317:                                              ; preds = %330, %306
  %318 = load i32, ptr %40, align 4
  %319 = icmp slt i32 %318, 300
  br i1 %319, label %320, label %333

320:                                              ; preds = %317
  %321 = load i32, ptr %40, align 4
  %322 = sext i32 %321 to i64
  %323 = getelementptr inbounds [300 x i8], ptr %38, i64 0, i64 %322
  %324 = load i8, ptr %323, align 1
  %325 = sext i8 %324 to i32
  %326 = load i32, ptr %40, align 4
  %327 = mul nsw i32 %325, %326
  %328 = load i32, ptr %39, align 4
  %329 = add nsw i32 %328, %327
  store i32 %329, ptr %39, align 4
  br label %330

330:                                              ; preds = %320
  %331 = load i32, ptr %40, align 4
  %332 = add nsw i32 %331, 1
  store i32 %332, ptr %40, align 4
  br label %317, !llvm.loop !20

333:                                              ; preds = %317
  %334 = load i32, ptr %39, align 4
  %335 = call i32 (ptr, ...) @printf(ptr noundef @.str.5, i32 noundef %334)
  %336 = load i32, ptr %39, align 4
  %337 = and i32 %336, 15
  ret i32 %337
}

; Function Attrs: nounwind
declare void @srand(i32 noundef) #7

; Function Attrs: nounwind
declare i32 @rand() #7

declare void @qsort(ptr noundef, i64 noundef, i64 noundef, ptr noundef) #6

; Function Attrs: nocallback nofree nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memmove.p0.p0.i64(ptr nocapture writeonly, ptr nocapture readonly, i64, i1 immarg) #1

attributes #0 = { noinline nounwind optnone uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback nofree nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { nocallback nofree nosync nounwind willreturn }
attributes #3 = { nocallback nofree nosync nounwind speculatable willreturn memory(none) }
attributes #4 = { nounwind willreturn memory(read) "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { nocallback nofree nounwind willreturn memory(argmem: write) }
attributes #6 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #7 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #8 = { nounwind willreturn memory(read) }
attributes #9 = { nounwind }

!llvm.module.flags = !{!0, !1, !2, !3, !4}
!llvm.ident = !{!5}

!0 = !{i32 1, !"wchar_size", i32 4}
!1 = !{i32 8, !"PIC Level", i32 2}
!2 = !{i32 7, !"PIE Level", i32 2}
!3 = !{i32 7, !"uwtable", i32 2}
!4 = !{i32 7, !"frame-pointer", i32 2}
!5 = !{!"Ubuntu clang version 18.1.3 (1ubuntu1)"}
!6 = distinct !{!6, !7}
!7 = !{!"llvm.loop.mustprogress"}
!8 = distinct !{!8, !7}
!9 = distinct !{!9, !7}
!10 = distinct !{!10, !7}
!11 = distinct !{!11, !7}
!12 = distinct !{!12, !7}
!13 = distinct !{!13, !7}
!14 = distinct !{!14, !7}
!15 = distinct !{!15, !7}
!16 = distinct !{!16, !7}
!17 = distinct !{!17, !7}
!18 = distinct !{!18, !7}
!19 = distinct !{!19, !7}
!20 = distinct !{!20, !7}
