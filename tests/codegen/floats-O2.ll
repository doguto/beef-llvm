; Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
; under the Apache License v2.0 with LLVM Exceptions.
; See LICENSE for license information.
; SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception


target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@.str = private unnamed_addr constant [31 x i8] c"%.9g %.9g %.9g %.9g %.9g %.9g \00", align 1
@.str.1 = private unnamed_addr constant [21 x i8] c"%.9g %.9g %.9g %.9g \00", align 1
@.str.2 = private unnamed_addr constant [16 x i8] c"%d%d%d%d%d%d%d \00", align 1
@.str.3 = private unnamed_addr constant [14 x i8] c"%d %ld %d %d \00", align 1
@.str.4 = private unnamed_addr constant [11 x i8] c"%u %lu %lu\00", align 1
@.str.6 = private unnamed_addr constant [37 x i8] c"%.17g %.17g %.17g %.17g %.17g %.17g \00", align 1
@.str.7 = private unnamed_addr constant [25 x i8] c"%.17g %.17g %.17g %.17g \00", align 1
@.str.8 = private unnamed_addr constant [43 x i8] c"%.21Lg %.21Lg %.21Lg %.21Lg %.21Lg %.21Lg \00", align 1
@.str.9 = private unnamed_addr constant [29 x i8] c"%.21Lg %.21Lg %.21Lg %.21Lg \00", align 1
@.str.10 = private unnamed_addr constant [19 x i8] c"%g %g %g %g %g %g\0A\00", align 1
@.str.11 = private unnamed_addr constant [37 x i8] c"%.17g %.17g %.17g %.17g %.17g %.17g\0A\00", align 1
@.str.12 = private unnamed_addr constant [43 x i8] c"%.21Lg %.21Lg %.21Lg %.21Lg %.21Lg %.21Lg\0A\00", align 1
@.str.13 = private unnamed_addr constant [45 x i8] c"%.17g %.17g %.17g %.17g %d%d%d%d%d%d %ld %d\0A\00", align 1
@.str.14 = private unnamed_addr constant [18 x i8] c"%g %g %g %g %d%d\0A\00", align 1
@__const.main.v = private unnamed_addr constant [16 x double] [double 0.000000e+00, double -0.000000e+00, double 1.000000e+00, double -1.000000e+00, double 1.500000e+00, double 2.250000e+00, double -3.700000e+00, double 1.000000e+10, double -1.000000e-10, double 0x419D6F3454800000, double 1.000000e+18, double 1.200000e+19, double 0x7FF0000000000000, double 0x7FF8000000000000, double 2.999970e-320, double 1.000000e-01], align 16
@.str.15 = private unnamed_addr constant [7 x i8] c"%.17g\0A\00", align 1

; Function Attrs: nofree noinline nounwind uwtable
define dso_local void @f32(float noundef %0, float noundef %1) local_unnamed_addr #0 {
  %3 = fadd float %0, %1
  %4 = fpext float %3 to double
  %5 = fsub float %0, %1
  %6 = fpext float %5 to double
  %7 = fmul float %0, %1
  %8 = fpext float %7 to double
  %9 = fdiv float %0, %1
  %10 = fpext float %9 to double
  %11 = fneg float %0
  %12 = fpext float %11 to double
  %13 = tail call float @fmodf(float noundef %0, float noundef %1) #7
  %14 = fpext float %13 to double
  %15 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, double noundef %4, double noundef %6, double noundef %8, double noundef %10, double noundef %12, double noundef %14)
  %16 = tail call float @sqrtf(float noundef %0) #7
  %17 = fpext float %16 to double
  %18 = tail call float @llvm.fabs.f32(float %0)
  %19 = fpext float %18 to double
  %20 = tail call float @llvm.floor.f32(float %0)
  %21 = fpext float %20 to double
  %22 = tail call float @llvm.copysign.f32(float %0, float %1)
  %23 = fpext float %22 to double
  %24 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.1, double noundef %17, double noundef %19, double noundef %21, double noundef %23)
  %25 = fcmp olt float %0, %1
  %26 = zext i1 %25 to i32
  %27 = fcmp ole float %0, %1
  %28 = zext i1 %27 to i32
  %29 = fcmp ogt float %0, %1
  %30 = zext i1 %29 to i32
  %31 = fcmp oge float %0, %1
  %32 = zext i1 %31 to i32
  %33 = fcmp oeq float %0, %1
  %34 = zext i1 %33 to i32
  %35 = fcmp une float %0, %1
  %36 = zext i1 %35 to i32
  %37 = xor i1 %25, true
  %38 = zext i1 %37 to i32
  %39 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.2, i32 noundef %26, i32 noundef %28, i32 noundef %30, i32 noundef %32, i32 noundef %34, i32 noundef %36, i32 noundef %38)
  %40 = fpext float %0 to double
  %41 = fcmp ogt float %0, -1.000000e+09
  %42 = fcmp olt float %0, 1.000000e+09
  %43 = and i1 %41, %42
  br i1 %43, label %44, label %56

44:                                               ; preds = %2
  %45 = fptosi float %0 to i32
  %46 = fptosi float %0 to i64
  %47 = fcmp ogt float %0, -3.000000e+04
  %48 = fcmp olt float %0, 3.000000e+04
  %49 = and i1 %47, %48
  %50 = fptosi float %0 to i16
  %51 = sext i16 %50 to i32
  %52 = select i1 %49, i32 %51, i32 1
  %53 = shl i32 %45, 24
  %54 = ashr exact i32 %53, 24
  %55 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.3, i32 noundef %45, i64 noundef %46, i32 noundef %52, i32 noundef %54)
  br label %56

56:                                               ; preds = %44, %2
  %57 = fcmp oge float %0, 0.000000e+00
  %58 = fcmp olt double %40, 1.000000e+19
  %59 = and i1 %57, %58
  br i1 %59, label %60, label %70

60:                                               ; preds = %56
  %61 = fcmp olt float %0, 4.000000e+09
  %62 = select i1 %61, float %0, float 0.000000e+00
  %63 = fptoui float %62 to i32
  %64 = fptoui float %0 to i64
  %65 = fcmp olt double %40, 1.000000e+18
  %66 = fmul float %0, 1.000000e+01
  %67 = select i1 %65, float %66, float %0
  %68 = fptoui float %67 to i64
  %69 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.4, i32 noundef %63, i64 noundef %64, i64 noundef %68)
  br label %70

70:                                               ; preds = %60, %56
  %71 = tail call i32 @putchar(i32 10)
  ret void
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr nocapture noundef readonly, ...) local_unnamed_addr #1

; Function Attrs: mustprogress nofree nounwind willreturn memory(write)
declare float @fmodf(float noundef, float noundef) local_unnamed_addr #2

; Function Attrs: mustprogress nofree nounwind willreturn memory(write)
declare float @sqrtf(float noundef) local_unnamed_addr #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare float @llvm.fabs.f32(float) #3

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare float @llvm.floor.f32(float) #3

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare float @llvm.copysign.f32(float, float) #3

; Function Attrs: nofree noinline nounwind uwtable
define dso_local void @f64(double noundef %0, double noundef %1) local_unnamed_addr #0 {
  %3 = fadd double %0, %1
  %4 = fsub double %0, %1
  %5 = fmul double %0, %1
  %6 = fdiv double %0, %1
  %7 = fneg double %0
  %8 = tail call double @fmod(double noundef %0, double noundef %1) #7
  %9 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.6, double noundef %3, double noundef %4, double noundef %5, double noundef %6, double noundef %7, double noundef %8)
  %10 = tail call double @sqrt(double noundef %0) #7
  %11 = tail call double @llvm.fabs.f64(double %0)
  %12 = tail call double @llvm.floor.f64(double %0)
  %13 = tail call double @llvm.copysign.f64(double %0, double %1)
  %14 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.7, double noundef %10, double noundef %11, double noundef %12, double noundef %13)
  %15 = fcmp olt double %0, %1
  %16 = zext i1 %15 to i32
  %17 = fcmp ole double %0, %1
  %18 = zext i1 %17 to i32
  %19 = fcmp ogt double %0, %1
  %20 = zext i1 %19 to i32
  %21 = fcmp oge double %0, %1
  %22 = zext i1 %21 to i32
  %23 = fcmp oeq double %0, %1
  %24 = zext i1 %23 to i32
  %25 = fcmp une double %0, %1
  %26 = zext i1 %25 to i32
  %27 = xor i1 %15, true
  %28 = zext i1 %27 to i32
  %29 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.2, i32 noundef %16, i32 noundef %18, i32 noundef %20, i32 noundef %22, i32 noundef %24, i32 noundef %26, i32 noundef %28)
  %30 = fcmp ogt double %0, -1.000000e+09
  %31 = fcmp olt double %0, 1.000000e+09
  %32 = and i1 %30, %31
  br i1 %32, label %33, label %45

33:                                               ; preds = %2
  %34 = fptosi double %0 to i32
  %35 = fptosi double %0 to i64
  %36 = fcmp ogt double %0, -3.000000e+04
  %37 = fcmp olt double %0, 3.000000e+04
  %38 = and i1 %36, %37
  %39 = fptosi double %0 to i16
  %40 = sext i16 %39 to i32
  %41 = select i1 %38, i32 %40, i32 1
  %42 = shl i32 %34, 24
  %43 = ashr exact i32 %42, 24
  %44 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.3, i32 noundef %34, i64 noundef %35, i32 noundef %41, i32 noundef %43)
  br label %45

45:                                               ; preds = %33, %2
  %46 = fcmp oge double %0, 0.000000e+00
  %47 = fcmp olt double %0, 1.000000e+19
  %48 = and i1 %46, %47
  br i1 %48, label %49, label %59

49:                                               ; preds = %45
  %50 = fcmp olt double %0, 4.000000e+09
  %51 = select i1 %50, double %0, double 0.000000e+00
  %52 = fptoui double %51 to i32
  %53 = fptoui double %0 to i64
  %54 = fcmp olt double %0, 1.000000e+18
  %55 = fmul double %0, 1.000000e+01
  %56 = select i1 %54, double %55, double %0
  %57 = fptoui double %56 to i64
  %58 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.4, i32 noundef %52, i64 noundef %53, i64 noundef %57)
  br label %59

59:                                               ; preds = %49, %45
  %60 = tail call i32 @putchar(i32 10)
  ret void
}

; Function Attrs: mustprogress nofree nounwind willreturn memory(write)
declare double @fmod(double noundef, double noundef) local_unnamed_addr #2

; Function Attrs: mustprogress nofree nounwind willreturn memory(write)
declare double @sqrt(double noundef) local_unnamed_addr #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare double @llvm.fabs.f64(double) #3

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare double @llvm.floor.f64(double) #3

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare double @llvm.copysign.f64(double, double) #3

; Function Attrs: nofree noinline nounwind uwtable
define dso_local void @f80(x86_fp80 noundef %0, x86_fp80 noundef %1) local_unnamed_addr #0 {
  %3 = fadd x86_fp80 %0, %1
  %4 = fsub x86_fp80 %0, %1
  %5 = fmul x86_fp80 %0, %1
  %6 = fdiv x86_fp80 %0, %1
  %7 = fneg x86_fp80 %0
  %8 = tail call x86_fp80 @fmodl(x86_fp80 noundef %0, x86_fp80 noundef %1) #7
  %9 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.8, x86_fp80 noundef %3, x86_fp80 noundef %4, x86_fp80 noundef %5, x86_fp80 noundef %6, x86_fp80 noundef %7, x86_fp80 noundef %8)
  %10 = tail call x86_fp80 @sqrtl(x86_fp80 noundef %0) #7
  %11 = tail call x86_fp80 @llvm.fabs.f80(x86_fp80 %0)
  %12 = tail call x86_fp80 @llvm.floor.f80(x86_fp80 %0)
  %13 = tail call x86_fp80 @llvm.copysign.f80(x86_fp80 %0, x86_fp80 %1)
  %14 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.9, x86_fp80 noundef %10, x86_fp80 noundef %11, x86_fp80 noundef %12, x86_fp80 noundef %13)
  %15 = fcmp olt x86_fp80 %0, %1
  %16 = zext i1 %15 to i32
  %17 = fcmp ole x86_fp80 %0, %1
  %18 = zext i1 %17 to i32
  %19 = fcmp ogt x86_fp80 %0, %1
  %20 = zext i1 %19 to i32
  %21 = fcmp oge x86_fp80 %0, %1
  %22 = zext i1 %21 to i32
  %23 = fcmp oeq x86_fp80 %0, %1
  %24 = zext i1 %23 to i32
  %25 = fcmp une x86_fp80 %0, %1
  %26 = zext i1 %25 to i32
  %27 = xor i1 %15, true
  %28 = zext i1 %27 to i32
  %29 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.2, i32 noundef %16, i32 noundef %18, i32 noundef %20, i32 noundef %22, i32 noundef %24, i32 noundef %26, i32 noundef %28)
  %30 = fcmp ogt x86_fp80 %0, 0xKC01CEE6B280000000000
  %31 = fcmp olt x86_fp80 %0, 0xK401CEE6B280000000000
  %32 = and i1 %30, %31
  br i1 %32, label %33, label %45

33:                                               ; preds = %2
  %34 = fptosi x86_fp80 %0 to i32
  %35 = fptosi x86_fp80 %0 to i64
  %36 = fcmp ogt x86_fp80 %0, 0xKC00DEA60000000000000
  %37 = fcmp olt x86_fp80 %0, 0xK400DEA60000000000000
  %38 = and i1 %36, %37
  %39 = fptosi x86_fp80 %0 to i16
  %40 = sext i16 %39 to i32
  %41 = select i1 %38, i32 %40, i32 1
  %42 = shl i32 %34, 24
  %43 = ashr exact i32 %42, 24
  %44 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.3, i32 noundef %34, i64 noundef %35, i32 noundef %41, i32 noundef %43)
  br label %45

45:                                               ; preds = %33, %2
  %46 = fcmp oge x86_fp80 %0, 0xK00000000000000000000
  %47 = fcmp olt x86_fp80 %0, 0xK403E8AC7230489E80000
  %48 = and i1 %46, %47
  br i1 %48, label %49, label %59

49:                                               ; preds = %45
  %50 = fcmp olt x86_fp80 %0, 0xK401EEE6B280000000000
  %51 = select i1 %50, x86_fp80 %0, x86_fp80 0xK00000000000000000000
  %52 = fptoui x86_fp80 %51 to i32
  %53 = fptoui x86_fp80 %0 to i64
  %54 = fcmp olt x86_fp80 %0, 0xK403ADE0B6B3A76400000
  %55 = fmul x86_fp80 %0, 0xK4002A000000000000000
  %56 = select i1 %54, x86_fp80 %55, x86_fp80 %0
  %57 = fptoui x86_fp80 %56 to i64
  %58 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.4, i32 noundef %52, i64 noundef %53, i64 noundef %57)
  br label %59

59:                                               ; preds = %49, %45
  %60 = tail call i32 @putchar(i32 10)
  ret void
}

; Function Attrs: mustprogress nofree nounwind willreturn memory(write)
declare x86_fp80 @fmodl(x86_fp80 noundef, x86_fp80 noundef) local_unnamed_addr #2

; Function Attrs: mustprogress nofree nounwind willreturn memory(write)
declare x86_fp80 @sqrtl(x86_fp80 noundef) local_unnamed_addr #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare x86_fp80 @llvm.fabs.f80(x86_fp80) #3

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare x86_fp80 @llvm.floor.f80(x86_fp80) #3

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare x86_fp80 @llvm.copysign.f80(x86_fp80, x86_fp80) #3

; Function Attrs: nofree noinline nounwind uwtable
define dso_local void @conv(i64 noundef %0, i64 noundef %1, i32 noundef %2, i32 noundef %3, i16 noundef signext %4, i8 noundef zeroext %5) local_unnamed_addr #0 {
  %7 = sitofp i64 %0 to float
  %8 = fpext float %7 to double
  %9 = uitofp i64 %1 to float
  %10 = fpext float %9 to double
  %11 = sitofp i32 %2 to float
  %12 = fpext float %11 to double
  %13 = uitofp i32 %3 to float
  %14 = fpext float %13 to double
  %15 = sitofp i16 %4 to double
  %16 = uitofp i8 %5 to double
  %17 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.10, double noundef %8, double noundef %10, double noundef %12, double noundef %14, double noundef %15, double noundef %16)
  %18 = sitofp i64 %0 to double
  %19 = uitofp i64 %1 to double
  %20 = sitofp i32 %2 to double
  %21 = uitofp i32 %3 to double
  %22 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.11, double noundef %18, double noundef %19, double noundef %20, double noundef %21, double noundef %15, double noundef %16)
  %23 = sitofp i64 %0 to x86_fp80
  %24 = uitofp i64 %1 to x86_fp80
  %25 = sitofp i32 %2 to x86_fp80
  %26 = uitofp i32 %3 to x86_fp80
  %27 = sitofp i16 %4 to x86_fp80
  %28 = uitofp i8 %5 to x86_fp80
  %29 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.12, x86_fp80 noundef %23, x86_fp80 noundef %24, x86_fp80 noundef %25, x86_fp80 noundef %26, x86_fp80 noundef %27, x86_fp80 noundef %28)
  ret void
}

; Function Attrs: nofree noinline nounwind uwtable
define dso_local void @q(fp128 noundef %0, fp128 noundef %1) local_unnamed_addr #0 {
  %3 = fadd fp128 %0, %1
  %4 = fptrunc fp128 %3 to double
  %5 = fsub fp128 %0, %1
  %6 = fptrunc fp128 %5 to double
  %7 = fmul fp128 %0, %1
  %8 = fptrunc fp128 %7 to double
  %9 = fdiv fp128 %0, %1
  %10 = fptrunc fp128 %9 to double
  %11 = fcmp olt fp128 %0, %1
  %12 = zext i1 %11 to i32
  %13 = fcmp ole fp128 %0, %1
  %14 = zext i1 %13 to i32
  %15 = fcmp ogt fp128 %0, %1
  %16 = zext i1 %15 to i32
  %17 = fcmp oge fp128 %0, %1
  %18 = zext i1 %17 to i32
  %19 = fcmp oeq fp128 %0, %1
  %20 = zext i1 %19 to i32
  %21 = fcmp une fp128 %0, %1
  %22 = zext i1 %21 to i32
  %23 = fptosi fp128 %0 to i64
  %24 = fptosi fp128 %1 to i32
  %25 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.13, double noundef %4, double noundef %6, double noundef %8, double noundef %10, i32 noundef %12, i32 noundef %14, i32 noundef %16, i32 noundef %18, i32 noundef %20, i32 noundef %22, i64 noundef %23, i32 noundef %24)
  ret void
}

; Function Attrs: nofree noinline nounwind uwtable
define dso_local void @h(half noundef %0, half noundef %1) local_unnamed_addr #0 {
  %3 = fadd half %0, %1
  %4 = fpext half %3 to double
  %5 = fsub half %0, %1
  %6 = fpext half %5 to double
  %7 = fmul half %0, %1
  %8 = fpext half %7 to double
  %9 = fdiv half %0, %1
  %10 = fpext half %9 to double
  %11 = fcmp olt half %0, %1
  %12 = zext i1 %11 to i32
  %13 = fcmp oeq half %0, %1
  %14 = zext i1 %13 to i32
  %15 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.14, double noundef %4, double noundef %6, double noundef %8, double noundef %10, i32 noundef %12, i32 noundef %14)
  ret void
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local double @many(double noundef %0, float noundef %1, i32 noundef %2, double noundef %3, x86_fp80 noundef %4, float noundef %5, double noundef %6, double noundef %7, double noundef %8, double noundef %9, double noundef %10, i32 noundef %11, i32 noundef %12, i32 noundef %13, i32 noundef %14, i32 noundef %15, i32 noundef %16, x86_fp80 noundef %17) local_unnamed_addr #4 {
  %19 = sitofp i32 %2 to float
  %20 = fmul float %19, %1
  %21 = fpext float %20 to double
  %22 = fadd double %21, %0
  %23 = tail call double @llvm.fmuladd.f64(double %3, double 2.000000e+00, double %22)
  %24 = fpext double %23 to x86_fp80
  %25 = tail call x86_fp80 @llvm.fmuladd.f80(x86_fp80 %4, x86_fp80 0xK4000C000000000000000, x86_fp80 %24)
  %26 = fmul float %5, 4.000000e+00
  %27 = fpext float %26 to x86_fp80
  %28 = fadd x86_fp80 %25, %27
  %29 = fmul double %6, 5.000000e+00
  %30 = fpext double %29 to x86_fp80
  %31 = fadd x86_fp80 %28, %30
  %32 = fmul double %7, 6.000000e+00
  %33 = fpext double %32 to x86_fp80
  %34 = fadd x86_fp80 %31, %33
  %35 = fmul double %8, 7.000000e+00
  %36 = fpext double %35 to x86_fp80
  %37 = fadd x86_fp80 %34, %36
  %38 = fmul double %9, 8.000000e+00
  %39 = fpext double %38 to x86_fp80
  %40 = fadd x86_fp80 %37, %39
  %41 = fmul double %10, 9.000000e+00
  %42 = fpext double %41 to x86_fp80
  %43 = fadd x86_fp80 %40, %42
  %44 = mul nsw i32 %11, 10
  %45 = sitofp i32 %44 to x86_fp80
  %46 = fadd x86_fp80 %43, %45
  %47 = mul nsw i32 %12, 11
  %48 = sitofp i32 %47 to x86_fp80
  %49 = fadd x86_fp80 %46, %48
  %50 = mul nsw i32 %13, 12
  %51 = sitofp i32 %50 to x86_fp80
  %52 = fadd x86_fp80 %49, %51
  %53 = mul nsw i32 %14, 13
  %54 = sitofp i32 %53 to x86_fp80
  %55 = fadd x86_fp80 %52, %54
  %56 = mul nsw i32 %15, 14
  %57 = sitofp i32 %56 to x86_fp80
  %58 = fadd x86_fp80 %55, %57
  %59 = mul nsw i32 %16, 15
  %60 = sitofp i32 %59 to x86_fp80
  %61 = fadd x86_fp80 %58, %60
  %62 = fadd x86_fp80 %61, %17
  %63 = fptrunc x86_fp80 %62 to double
  ret double %63
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare double @llvm.fmuladd.f64(double, double, double) #3

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare x86_fp80 @llvm.fmuladd.f80(x86_fp80, x86_fp80, x86_fp80) #3

; Function Attrs: nofree nounwind uwtable
define dso_local noundef i32 @main() local_unnamed_addr #5 {
  br label %1

1:                                                ; preds = %0, %12
  %2 = phi i64 [ 0, %0 ], [ %13, %12 ]
  %3 = getelementptr inbounds [16 x double], ptr @__const.main.v, i64 0, i64 %2
  %4 = load double, ptr %3, align 8, !tbaa !5
  %5 = fptrunc double %4 to float
  %6 = icmp eq i64 %2, 13
  %7 = fpext double %4 to x86_fp80
  %8 = tail call double @llvm.fabs.f64(double %4)
  %9 = fcmp olt double %8, 1.000000e+15
  %10 = fpext double %4 to fp128
  %11 = fptrunc double %4 to half
  br label %18

12:                                               ; preds = %33
  %13 = add nuw nsw i64 %2, 1
  %14 = icmp eq i64 %13, 16
  br i1 %14, label %15, label %1, !llvm.loop !9

15:                                               ; preds = %12
  tail call void @conv(i64 noundef 0, i64 noundef 0, i32 noundef 0, i32 noundef 0, i16 noundef signext 0, i8 noundef zeroext 0)
  tail call void @conv(i64 noundef 1, i64 noundef 1, i32 noundef 1, i32 noundef 1, i16 noundef signext 1, i8 noundef zeroext 1)
  tail call void @conv(i64 noundef -1, i64 noundef -1, i32 noundef -1, i32 noundef -1, i16 noundef signext -1, i8 noundef zeroext -1)
  tail call void @conv(i64 noundef 123456789012345, i64 noundef 123456789012345, i32 noundef -2045911175, i32 noundef -2045911175, i16 noundef signext -8327, i8 noundef zeroext 121)
  tail call void @conv(i64 noundef -9223372036854775808, i64 noundef -9223372036854775808, i32 noundef 0, i32 noundef 0, i16 noundef signext 0, i8 noundef zeroext 0)
  tail call void @conv(i64 noundef 9223372036854775807, i64 noundef 9223372036854775807, i32 noundef -1, i32 noundef -1, i16 noundef signext -1, i8 noundef zeroext -1)
  tail call void @conv(i64 noundef 9223372036854775680, i64 noundef 9223372036854775680, i32 noundef -128, i32 noundef -128, i16 noundef signext -128, i8 noundef zeroext -128)
  tail call void @conv(i64 noundef 4294967424, i64 noundef 4294967424, i32 noundef 128, i32 noundef 128, i16 noundef signext 128, i8 noundef zeroext -128)
  tail call void @conv(i64 noundef -12345678901, i64 noundef -12345678901, i32 noundef 539222987, i32 noundef 539222987, i16 noundef signext -7221, i8 noundef zeroext -53)
  %16 = tail call double @many(double noundef 1.000000e+00, float noundef 2.000000e+00, i32 noundef 3, double noundef 4.000000e+00, x86_fp80 noundef 0xK4001A000000000000000, float noundef 6.000000e+00, double noundef 7.000000e+00, double noundef 8.000000e+00, double noundef 9.000000e+00, double noundef 1.000000e+01, double noundef 1.100000e+01, i32 noundef 12, i32 noundef 13, i32 noundef 14, i32 noundef 15, i32 noundef 16, i32 noundef 17, x86_fp80 noundef 0xK40039400000000000000)
  %17 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.15, double noundef %16)
  ret i32 0

18:                                               ; preds = %1, %33
  %19 = phi i64 [ 0, %1 ], [ %35, %33 ]
  %20 = getelementptr inbounds [16 x double], ptr @__const.main.v, i64 0, i64 %19
  %21 = load double, ptr %20, align 8, !tbaa !5
  tail call void @f64(double noundef %4, double noundef %21)
  %22 = fptrunc double %21 to float
  tail call void @f32(float noundef %5, float noundef %22)
  %23 = icmp eq i64 %19, 13
  %24 = or i1 %6, %23
  br i1 %24, label %27, label %25

25:                                               ; preds = %18
  %26 = fpext double %21 to x86_fp80
  tail call void @f80(x86_fp80 noundef %7, x86_fp80 noundef %26)
  br label %27

27:                                               ; preds = %25, %18
  %28 = tail call double @llvm.fabs.f64(double %21)
  %29 = fcmp olt double %28, 1.000000e+09
  %30 = and i1 %9, %29
  br i1 %30, label %31, label %33

31:                                               ; preds = %27
  %32 = fpext double %21 to fp128
  tail call void @q(fp128 noundef %10, fp128 noundef %32)
  br label %33

33:                                               ; preds = %31, %27
  %34 = fptrunc double %21 to half
  tail call void @h(half noundef %11, half noundef %34)
  %35 = add nuw nsw i64 %19, 1
  %36 = icmp eq i64 %35, 16
  br i1 %36, label %12, label %18, !llvm.loop !11
}

; Function Attrs: nofree nounwind
declare noundef i32 @putchar(i32 noundef) local_unnamed_addr #6

attributes #0 = { nofree noinline nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { mustprogress nofree nounwind willreturn memory(write) "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) }
attributes #4 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { nofree nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #6 = { nofree nounwind }
attributes #7 = { nounwind }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 1, !"wchar_size", i32 4}
!1 = !{i32 8, !"PIC Level", i32 2}
!2 = !{i32 7, !"PIE Level", i32 2}
!3 = !{i32 7, !"uwtable", i32 2}
!4 = !{!"Ubuntu clang version 18.1.3 (1ubuntu1)"}
!5 = !{!6, !6, i64 0}
!6 = !{!"double", !7, i64 0}
!7 = !{!"omnipotent char", !8, i64 0}
!8 = !{!"Simple C/C++ TBAA"}
!9 = distinct !{!9, !10}
!10 = !{!"llvm.loop.mustprogress"}
!11 = distinct !{!11, !10}
