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
@.str.5 = private unnamed_addr constant [1 x i8] zeroinitializer, align 1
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
@__const.main.w = private unnamed_addr constant [9 x i64] [i64 0, i64 1, i64 -1, i64 123456789012345, i64 -9223372036854775808, i64 9223372036854775807, i64 9223372036854775680, i64 4294967424, i64 -12345678901], align 16
@.str.15 = private unnamed_addr constant [7 x i8] c"%.17g\0A\00", align 1

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @f32(float noundef %0, float noundef %1) #0 {
  %3 = alloca float, align 4
  %4 = alloca float, align 4
  store float %0, ptr %3, align 4
  store float %1, ptr %4, align 4
  %5 = load float, ptr %3, align 4
  %6 = load float, ptr %4, align 4
  %7 = fadd float %5, %6
  %8 = fpext float %7 to double
  %9 = load float, ptr %3, align 4
  %10 = load float, ptr %4, align 4
  %11 = fsub float %9, %10
  %12 = fpext float %11 to double
  %13 = load float, ptr %3, align 4
  %14 = load float, ptr %4, align 4
  %15 = fmul float %13, %14
  %16 = fpext float %15 to double
  %17 = load float, ptr %3, align 4
  %18 = load float, ptr %4, align 4
  %19 = fdiv float %17, %18
  %20 = fpext float %19 to double
  %21 = load float, ptr %3, align 4
  %22 = fneg float %21
  %23 = fpext float %22 to double
  %24 = load float, ptr %3, align 4
  %25 = load float, ptr %4, align 4
  %26 = call float @fmodf(float noundef %24, float noundef %25) #5
  %27 = fpext float %26 to double
  %28 = call i32 (ptr, ...) @printf(ptr noundef @.str, double noundef %8, double noundef %12, double noundef %16, double noundef %20, double noundef %23, double noundef %27)
  %29 = load float, ptr %3, align 4
  %30 = call float @sqrtf(float noundef %29) #5
  %31 = fpext float %30 to double
  %32 = load float, ptr %3, align 4
  %33 = call float @llvm.fabs.f32(float %32)
  %34 = fpext float %33 to double
  %35 = load float, ptr %3, align 4
  %36 = call float @llvm.floor.f32(float %35)
  %37 = fpext float %36 to double
  %38 = load float, ptr %3, align 4
  %39 = load float, ptr %4, align 4
  %40 = call float @llvm.copysign.f32(float %38, float %39)
  %41 = fpext float %40 to double
  %42 = call i32 (ptr, ...) @printf(ptr noundef @.str.1, double noundef %31, double noundef %34, double noundef %37, double noundef %41)
  %43 = load float, ptr %3, align 4
  %44 = load float, ptr %4, align 4
  %45 = fcmp olt float %43, %44
  %46 = zext i1 %45 to i32
  %47 = load float, ptr %3, align 4
  %48 = load float, ptr %4, align 4
  %49 = fcmp ole float %47, %48
  %50 = zext i1 %49 to i32
  %51 = load float, ptr %3, align 4
  %52 = load float, ptr %4, align 4
  %53 = fcmp ogt float %51, %52
  %54 = zext i1 %53 to i32
  %55 = load float, ptr %3, align 4
  %56 = load float, ptr %4, align 4
  %57 = fcmp oge float %55, %56
  %58 = zext i1 %57 to i32
  %59 = load float, ptr %3, align 4
  %60 = load float, ptr %4, align 4
  %61 = fcmp oeq float %59, %60
  %62 = zext i1 %61 to i32
  %63 = load float, ptr %3, align 4
  %64 = load float, ptr %4, align 4
  %65 = fcmp une float %63, %64
  %66 = zext i1 %65 to i32
  %67 = load float, ptr %3, align 4
  %68 = load float, ptr %4, align 4
  %69 = fcmp olt float %67, %68
  %70 = xor i1 %69, true
  %71 = zext i1 %70 to i32
  %72 = call i32 (ptr, ...) @printf(ptr noundef @.str.2, i32 noundef %46, i32 noundef %50, i32 noundef %54, i32 noundef %58, i32 noundef %62, i32 noundef %66, i32 noundef %71)
  %73 = load float, ptr %3, align 4
  %74 = fpext float %73 to double
  %75 = fcmp ogt double %74, -1.000000e+09
  br i1 %75, label %76, label %104

76:                                               ; preds = %2
  %77 = load float, ptr %3, align 4
  %78 = fpext float %77 to double
  %79 = fcmp olt double %78, 1.000000e+09
  br i1 %79, label %80, label %104

80:                                               ; preds = %76
  %81 = load float, ptr %3, align 4
  %82 = fptosi float %81 to i32
  %83 = load float, ptr %3, align 4
  %84 = fptosi float %83 to i64
  %85 = load float, ptr %3, align 4
  %86 = fpext float %85 to double
  %87 = fcmp ogt double %86, -3.000000e+04
  br i1 %87, label %88, label %94

88:                                               ; preds = %80
  %89 = load float, ptr %3, align 4
  %90 = fpext float %89 to double
  %91 = fcmp olt double %90, 3.000000e+04
  br i1 %91, label %92, label %94

92:                                               ; preds = %88
  %93 = load float, ptr %3, align 4
  br label %95

94:                                               ; preds = %88, %80
  br label %95

95:                                               ; preds = %94, %92
  %96 = phi float [ %93, %92 ], [ 1.000000e+00, %94 ]
  %97 = fptosi float %96 to i16
  %98 = sext i16 %97 to i32
  %99 = load float, ptr %3, align 4
  %100 = fptosi float %99 to i32
  %101 = trunc i32 %100 to i8
  %102 = sext i8 %101 to i32
  %103 = call i32 (ptr, ...) @printf(ptr noundef @.str.3, i32 noundef %82, i64 noundef %84, i32 noundef %98, i32 noundef %102)
  br label %104

104:                                              ; preds = %95, %76, %2
  %105 = load float, ptr %3, align 4
  %106 = fcmp oge float %105, 0.000000e+00
  br i1 %106, label %107, label %135

107:                                              ; preds = %104
  %108 = load float, ptr %3, align 4
  %109 = fpext float %108 to double
  %110 = fcmp olt double %109, 1.000000e+19
  br i1 %110, label %111, label %135

111:                                              ; preds = %107
  %112 = load float, ptr %3, align 4
  %113 = fpext float %112 to double
  %114 = fcmp olt double %113, 4.000000e+09
  br i1 %114, label %115, label %117

115:                                              ; preds = %111
  %116 = load float, ptr %3, align 4
  br label %118

117:                                              ; preds = %111
  br label %118

118:                                              ; preds = %117, %115
  %119 = phi float [ %116, %115 ], [ 0.000000e+00, %117 ]
  %120 = fptoui float %119 to i32
  %121 = load float, ptr %3, align 4
  %122 = fptoui float %121 to i64
  %123 = load float, ptr %3, align 4
  %124 = fpext float %123 to double
  %125 = fcmp olt double %124, 1.000000e+18
  br i1 %125, label %126, label %129

126:                                              ; preds = %118
  %127 = load float, ptr %3, align 4
  %128 = fmul float %127, 1.000000e+01
  br label %131

129:                                              ; preds = %118
  %130 = load float, ptr %3, align 4
  br label %131

131:                                              ; preds = %129, %126
  %132 = phi float [ %128, %126 ], [ %130, %129 ]
  %133 = fptoui float %132 to i64
  %134 = call i32 (ptr, ...) @printf(ptr noundef @.str.4, i32 noundef %120, i64 noundef %122, i64 noundef %133)
  br label %135

135:                                              ; preds = %131, %107, %104
  %136 = call i32 @puts(ptr noundef @.str.5)
  ret void
}

declare i32 @printf(ptr noundef, ...) #1

; Function Attrs: nounwind
declare float @fmodf(float noundef, float noundef) #2

; Function Attrs: nounwind
declare float @sqrtf(float noundef) #2

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare float @llvm.fabs.f32(float) #3

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare float @llvm.floor.f32(float) #3

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare float @llvm.copysign.f32(float, float) #3

declare i32 @puts(ptr noundef) #1

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @f64(double noundef %0, double noundef %1) #0 {
  %3 = alloca double, align 8
  %4 = alloca double, align 8
  store double %0, ptr %3, align 8
  store double %1, ptr %4, align 8
  %5 = load double, ptr %3, align 8
  %6 = load double, ptr %4, align 8
  %7 = fadd double %5, %6
  %8 = load double, ptr %3, align 8
  %9 = load double, ptr %4, align 8
  %10 = fsub double %8, %9
  %11 = load double, ptr %3, align 8
  %12 = load double, ptr %4, align 8
  %13 = fmul double %11, %12
  %14 = load double, ptr %3, align 8
  %15 = load double, ptr %4, align 8
  %16 = fdiv double %14, %15
  %17 = load double, ptr %3, align 8
  %18 = fneg double %17
  %19 = load double, ptr %3, align 8
  %20 = load double, ptr %4, align 8
  %21 = call double @fmod(double noundef %19, double noundef %20) #5
  %22 = call i32 (ptr, ...) @printf(ptr noundef @.str.6, double noundef %7, double noundef %10, double noundef %13, double noundef %16, double noundef %18, double noundef %21)
  %23 = load double, ptr %3, align 8
  %24 = call double @sqrt(double noundef %23) #5
  %25 = load double, ptr %3, align 8
  %26 = call double @llvm.fabs.f64(double %25)
  %27 = load double, ptr %3, align 8
  %28 = call double @llvm.floor.f64(double %27)
  %29 = load double, ptr %3, align 8
  %30 = load double, ptr %4, align 8
  %31 = call double @llvm.copysign.f64(double %29, double %30)
  %32 = call i32 (ptr, ...) @printf(ptr noundef @.str.7, double noundef %24, double noundef %26, double noundef %28, double noundef %31)
  %33 = load double, ptr %3, align 8
  %34 = load double, ptr %4, align 8
  %35 = fcmp olt double %33, %34
  %36 = zext i1 %35 to i32
  %37 = load double, ptr %3, align 8
  %38 = load double, ptr %4, align 8
  %39 = fcmp ole double %37, %38
  %40 = zext i1 %39 to i32
  %41 = load double, ptr %3, align 8
  %42 = load double, ptr %4, align 8
  %43 = fcmp ogt double %41, %42
  %44 = zext i1 %43 to i32
  %45 = load double, ptr %3, align 8
  %46 = load double, ptr %4, align 8
  %47 = fcmp oge double %45, %46
  %48 = zext i1 %47 to i32
  %49 = load double, ptr %3, align 8
  %50 = load double, ptr %4, align 8
  %51 = fcmp oeq double %49, %50
  %52 = zext i1 %51 to i32
  %53 = load double, ptr %3, align 8
  %54 = load double, ptr %4, align 8
  %55 = fcmp une double %53, %54
  %56 = zext i1 %55 to i32
  %57 = load double, ptr %3, align 8
  %58 = load double, ptr %4, align 8
  %59 = fcmp olt double %57, %58
  %60 = xor i1 %59, true
  %61 = zext i1 %60 to i32
  %62 = call i32 (ptr, ...) @printf(ptr noundef @.str.2, i32 noundef %36, i32 noundef %40, i32 noundef %44, i32 noundef %48, i32 noundef %52, i32 noundef %56, i32 noundef %61)
  %63 = load double, ptr %3, align 8
  %64 = fcmp ogt double %63, -1.000000e+09
  br i1 %64, label %65, label %90

65:                                               ; preds = %2
  %66 = load double, ptr %3, align 8
  %67 = fcmp olt double %66, 1.000000e+09
  br i1 %67, label %68, label %90

68:                                               ; preds = %65
  %69 = load double, ptr %3, align 8
  %70 = fptosi double %69 to i32
  %71 = load double, ptr %3, align 8
  %72 = fptosi double %71 to i64
  %73 = load double, ptr %3, align 8
  %74 = fcmp ogt double %73, -3.000000e+04
  br i1 %74, label %75, label %80

75:                                               ; preds = %68
  %76 = load double, ptr %3, align 8
  %77 = fcmp olt double %76, 3.000000e+04
  br i1 %77, label %78, label %80

78:                                               ; preds = %75
  %79 = load double, ptr %3, align 8
  br label %81

80:                                               ; preds = %75, %68
  br label %81

81:                                               ; preds = %80, %78
  %82 = phi double [ %79, %78 ], [ 1.000000e+00, %80 ]
  %83 = fptosi double %82 to i16
  %84 = sext i16 %83 to i32
  %85 = load double, ptr %3, align 8
  %86 = fptosi double %85 to i32
  %87 = trunc i32 %86 to i8
  %88 = sext i8 %87 to i32
  %89 = call i32 (ptr, ...) @printf(ptr noundef @.str.3, i32 noundef %70, i64 noundef %72, i32 noundef %84, i32 noundef %88)
  br label %90

90:                                               ; preds = %81, %65, %2
  %91 = load double, ptr %3, align 8
  %92 = fcmp oge double %91, 0.000000e+00
  br i1 %92, label %93, label %118

93:                                               ; preds = %90
  %94 = load double, ptr %3, align 8
  %95 = fcmp olt double %94, 1.000000e+19
  br i1 %95, label %96, label %118

96:                                               ; preds = %93
  %97 = load double, ptr %3, align 8
  %98 = fcmp olt double %97, 4.000000e+09
  br i1 %98, label %99, label %101

99:                                               ; preds = %96
  %100 = load double, ptr %3, align 8
  br label %102

101:                                              ; preds = %96
  br label %102

102:                                              ; preds = %101, %99
  %103 = phi double [ %100, %99 ], [ 0.000000e+00, %101 ]
  %104 = fptoui double %103 to i32
  %105 = load double, ptr %3, align 8
  %106 = fptoui double %105 to i64
  %107 = load double, ptr %3, align 8
  %108 = fcmp olt double %107, 1.000000e+18
  br i1 %108, label %109, label %112

109:                                              ; preds = %102
  %110 = load double, ptr %3, align 8
  %111 = fmul double %110, 1.000000e+01
  br label %114

112:                                              ; preds = %102
  %113 = load double, ptr %3, align 8
  br label %114

114:                                              ; preds = %112, %109
  %115 = phi double [ %111, %109 ], [ %113, %112 ]
  %116 = fptoui double %115 to i64
  %117 = call i32 (ptr, ...) @printf(ptr noundef @.str.4, i32 noundef %104, i64 noundef %106, i64 noundef %116)
  br label %118

118:                                              ; preds = %114, %93, %90
  %119 = call i32 @puts(ptr noundef @.str.5)
  ret void
}

; Function Attrs: nounwind
declare double @fmod(double noundef, double noundef) #2

; Function Attrs: nounwind
declare double @sqrt(double noundef) #2

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare double @llvm.fabs.f64(double) #3

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare double @llvm.floor.f64(double) #3

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare double @llvm.copysign.f64(double, double) #3

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @f80(x86_fp80 noundef %0, x86_fp80 noundef %1) #0 {
  %3 = alloca x86_fp80, align 16
  %4 = alloca x86_fp80, align 16
  store x86_fp80 %0, ptr %3, align 16
  store x86_fp80 %1, ptr %4, align 16
  %5 = load x86_fp80, ptr %3, align 16
  %6 = load x86_fp80, ptr %4, align 16
  %7 = fadd x86_fp80 %5, %6
  %8 = load x86_fp80, ptr %3, align 16
  %9 = load x86_fp80, ptr %4, align 16
  %10 = fsub x86_fp80 %8, %9
  %11 = load x86_fp80, ptr %3, align 16
  %12 = load x86_fp80, ptr %4, align 16
  %13 = fmul x86_fp80 %11, %12
  %14 = load x86_fp80, ptr %3, align 16
  %15 = load x86_fp80, ptr %4, align 16
  %16 = fdiv x86_fp80 %14, %15
  %17 = load x86_fp80, ptr %3, align 16
  %18 = fneg x86_fp80 %17
  %19 = load x86_fp80, ptr %3, align 16
  %20 = load x86_fp80, ptr %4, align 16
  %21 = call x86_fp80 @fmodl(x86_fp80 noundef %19, x86_fp80 noundef %20) #5
  %22 = call i32 (ptr, ...) @printf(ptr noundef @.str.8, x86_fp80 noundef %7, x86_fp80 noundef %10, x86_fp80 noundef %13, x86_fp80 noundef %16, x86_fp80 noundef %18, x86_fp80 noundef %21)
  %23 = load x86_fp80, ptr %3, align 16
  %24 = call x86_fp80 @sqrtl(x86_fp80 noundef %23) #5
  %25 = load x86_fp80, ptr %3, align 16
  %26 = call x86_fp80 @llvm.fabs.f80(x86_fp80 %25)
  %27 = load x86_fp80, ptr %3, align 16
  %28 = call x86_fp80 @llvm.floor.f80(x86_fp80 %27)
  %29 = load x86_fp80, ptr %3, align 16
  %30 = load x86_fp80, ptr %4, align 16
  %31 = call x86_fp80 @llvm.copysign.f80(x86_fp80 %29, x86_fp80 %30)
  %32 = call i32 (ptr, ...) @printf(ptr noundef @.str.9, x86_fp80 noundef %24, x86_fp80 noundef %26, x86_fp80 noundef %28, x86_fp80 noundef %31)
  %33 = load x86_fp80, ptr %3, align 16
  %34 = load x86_fp80, ptr %4, align 16
  %35 = fcmp olt x86_fp80 %33, %34
  %36 = zext i1 %35 to i32
  %37 = load x86_fp80, ptr %3, align 16
  %38 = load x86_fp80, ptr %4, align 16
  %39 = fcmp ole x86_fp80 %37, %38
  %40 = zext i1 %39 to i32
  %41 = load x86_fp80, ptr %3, align 16
  %42 = load x86_fp80, ptr %4, align 16
  %43 = fcmp ogt x86_fp80 %41, %42
  %44 = zext i1 %43 to i32
  %45 = load x86_fp80, ptr %3, align 16
  %46 = load x86_fp80, ptr %4, align 16
  %47 = fcmp oge x86_fp80 %45, %46
  %48 = zext i1 %47 to i32
  %49 = load x86_fp80, ptr %3, align 16
  %50 = load x86_fp80, ptr %4, align 16
  %51 = fcmp oeq x86_fp80 %49, %50
  %52 = zext i1 %51 to i32
  %53 = load x86_fp80, ptr %3, align 16
  %54 = load x86_fp80, ptr %4, align 16
  %55 = fcmp une x86_fp80 %53, %54
  %56 = zext i1 %55 to i32
  %57 = load x86_fp80, ptr %3, align 16
  %58 = load x86_fp80, ptr %4, align 16
  %59 = fcmp olt x86_fp80 %57, %58
  %60 = xor i1 %59, true
  %61 = zext i1 %60 to i32
  %62 = call i32 (ptr, ...) @printf(ptr noundef @.str.2, i32 noundef %36, i32 noundef %40, i32 noundef %44, i32 noundef %48, i32 noundef %52, i32 noundef %56, i32 noundef %61)
  %63 = load x86_fp80, ptr %3, align 16
  %64 = fcmp ogt x86_fp80 %63, 0xKC01CEE6B280000000000
  br i1 %64, label %65, label %90

65:                                               ; preds = %2
  %66 = load x86_fp80, ptr %3, align 16
  %67 = fcmp olt x86_fp80 %66, 0xK401CEE6B280000000000
  br i1 %67, label %68, label %90

68:                                               ; preds = %65
  %69 = load x86_fp80, ptr %3, align 16
  %70 = fptosi x86_fp80 %69 to i32
  %71 = load x86_fp80, ptr %3, align 16
  %72 = fptosi x86_fp80 %71 to i64
  %73 = load x86_fp80, ptr %3, align 16
  %74 = fcmp ogt x86_fp80 %73, 0xKC00DEA60000000000000
  br i1 %74, label %75, label %80

75:                                               ; preds = %68
  %76 = load x86_fp80, ptr %3, align 16
  %77 = fcmp olt x86_fp80 %76, 0xK400DEA60000000000000
  br i1 %77, label %78, label %80

78:                                               ; preds = %75
  %79 = load x86_fp80, ptr %3, align 16
  br label %81

80:                                               ; preds = %75, %68
  br label %81

81:                                               ; preds = %80, %78
  %82 = phi x86_fp80 [ %79, %78 ], [ 0xK3FFF8000000000000000, %80 ]
  %83 = fptosi x86_fp80 %82 to i16
  %84 = sext i16 %83 to i32
  %85 = load x86_fp80, ptr %3, align 16
  %86 = fptosi x86_fp80 %85 to i32
  %87 = trunc i32 %86 to i8
  %88 = sext i8 %87 to i32
  %89 = call i32 (ptr, ...) @printf(ptr noundef @.str.3, i32 noundef %70, i64 noundef %72, i32 noundef %84, i32 noundef %88)
  br label %90

90:                                               ; preds = %81, %65, %2
  %91 = load x86_fp80, ptr %3, align 16
  %92 = fcmp oge x86_fp80 %91, 0xK00000000000000000000
  br i1 %92, label %93, label %118

93:                                               ; preds = %90
  %94 = load x86_fp80, ptr %3, align 16
  %95 = fcmp olt x86_fp80 %94, 0xK403E8AC7230489E80000
  br i1 %95, label %96, label %118

96:                                               ; preds = %93
  %97 = load x86_fp80, ptr %3, align 16
  %98 = fcmp olt x86_fp80 %97, 0xK401EEE6B280000000000
  br i1 %98, label %99, label %101

99:                                               ; preds = %96
  %100 = load x86_fp80, ptr %3, align 16
  br label %102

101:                                              ; preds = %96
  br label %102

102:                                              ; preds = %101, %99
  %103 = phi x86_fp80 [ %100, %99 ], [ 0xK00000000000000000000, %101 ]
  %104 = fptoui x86_fp80 %103 to i32
  %105 = load x86_fp80, ptr %3, align 16
  %106 = fptoui x86_fp80 %105 to i64
  %107 = load x86_fp80, ptr %3, align 16
  %108 = fcmp olt x86_fp80 %107, 0xK403ADE0B6B3A76400000
  br i1 %108, label %109, label %112

109:                                              ; preds = %102
  %110 = load x86_fp80, ptr %3, align 16
  %111 = fmul x86_fp80 %110, 0xK4002A000000000000000
  br label %114

112:                                              ; preds = %102
  %113 = load x86_fp80, ptr %3, align 16
  br label %114

114:                                              ; preds = %112, %109
  %115 = phi x86_fp80 [ %111, %109 ], [ %113, %112 ]
  %116 = fptoui x86_fp80 %115 to i64
  %117 = call i32 (ptr, ...) @printf(ptr noundef @.str.4, i32 noundef %104, i64 noundef %106, i64 noundef %116)
  br label %118

118:                                              ; preds = %114, %93, %90
  %119 = call i32 @puts(ptr noundef @.str.5)
  ret void
}

; Function Attrs: nounwind
declare x86_fp80 @fmodl(x86_fp80 noundef, x86_fp80 noundef) #2

; Function Attrs: nounwind
declare x86_fp80 @sqrtl(x86_fp80 noundef) #2

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare x86_fp80 @llvm.fabs.f80(x86_fp80) #3

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare x86_fp80 @llvm.floor.f80(x86_fp80) #3

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare x86_fp80 @llvm.copysign.f80(x86_fp80, x86_fp80) #3

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @conv(i64 noundef %0, i64 noundef %1, i32 noundef %2, i32 noundef %3, i16 noundef signext %4, i8 noundef zeroext %5) #0 {
  %7 = alloca i64, align 8
  %8 = alloca i64, align 8
  %9 = alloca i32, align 4
  %10 = alloca i32, align 4
  %11 = alloca i16, align 2
  %12 = alloca i8, align 1
  store i64 %0, ptr %7, align 8
  store i64 %1, ptr %8, align 8
  store i32 %2, ptr %9, align 4
  store i32 %3, ptr %10, align 4
  store i16 %4, ptr %11, align 2
  store i8 %5, ptr %12, align 1
  %13 = load i64, ptr %7, align 8
  %14 = sitofp i64 %13 to float
  %15 = fpext float %14 to double
  %16 = load i64, ptr %8, align 8
  %17 = uitofp i64 %16 to float
  %18 = fpext float %17 to double
  %19 = load i32, ptr %9, align 4
  %20 = sitofp i32 %19 to float
  %21 = fpext float %20 to double
  %22 = load i32, ptr %10, align 4
  %23 = uitofp i32 %22 to float
  %24 = fpext float %23 to double
  %25 = load i16, ptr %11, align 2
  %26 = sitofp i16 %25 to float
  %27 = fpext float %26 to double
  %28 = load i8, ptr %12, align 1
  %29 = uitofp i8 %28 to float
  %30 = fpext float %29 to double
  %31 = call i32 (ptr, ...) @printf(ptr noundef @.str.10, double noundef %15, double noundef %18, double noundef %21, double noundef %24, double noundef %27, double noundef %30)
  %32 = load i64, ptr %7, align 8
  %33 = sitofp i64 %32 to double
  %34 = load i64, ptr %8, align 8
  %35 = uitofp i64 %34 to double
  %36 = load i32, ptr %9, align 4
  %37 = sitofp i32 %36 to double
  %38 = load i32, ptr %10, align 4
  %39 = uitofp i32 %38 to double
  %40 = load i16, ptr %11, align 2
  %41 = sitofp i16 %40 to double
  %42 = load i8, ptr %12, align 1
  %43 = uitofp i8 %42 to double
  %44 = call i32 (ptr, ...) @printf(ptr noundef @.str.11, double noundef %33, double noundef %35, double noundef %37, double noundef %39, double noundef %41, double noundef %43)
  %45 = load i64, ptr %7, align 8
  %46 = sitofp i64 %45 to x86_fp80
  %47 = load i64, ptr %8, align 8
  %48 = uitofp i64 %47 to x86_fp80
  %49 = load i32, ptr %9, align 4
  %50 = sitofp i32 %49 to x86_fp80
  %51 = load i32, ptr %10, align 4
  %52 = uitofp i32 %51 to x86_fp80
  %53 = load i16, ptr %11, align 2
  %54 = sitofp i16 %53 to x86_fp80
  %55 = load i8, ptr %12, align 1
  %56 = uitofp i8 %55 to x86_fp80
  %57 = call i32 (ptr, ...) @printf(ptr noundef @.str.12, x86_fp80 noundef %46, x86_fp80 noundef %48, x86_fp80 noundef %50, x86_fp80 noundef %52, x86_fp80 noundef %54, x86_fp80 noundef %56)
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @q(fp128 noundef %0, fp128 noundef %1) #0 {
  %3 = alloca fp128, align 16
  %4 = alloca fp128, align 16
  store fp128 %0, ptr %3, align 16
  store fp128 %1, ptr %4, align 16
  %5 = load fp128, ptr %3, align 16
  %6 = load fp128, ptr %4, align 16
  %7 = fadd fp128 %5, %6
  %8 = fptrunc fp128 %7 to double
  %9 = load fp128, ptr %3, align 16
  %10 = load fp128, ptr %4, align 16
  %11 = fsub fp128 %9, %10
  %12 = fptrunc fp128 %11 to double
  %13 = load fp128, ptr %3, align 16
  %14 = load fp128, ptr %4, align 16
  %15 = fmul fp128 %13, %14
  %16 = fptrunc fp128 %15 to double
  %17 = load fp128, ptr %3, align 16
  %18 = load fp128, ptr %4, align 16
  %19 = fdiv fp128 %17, %18
  %20 = fptrunc fp128 %19 to double
  %21 = load fp128, ptr %3, align 16
  %22 = load fp128, ptr %4, align 16
  %23 = fcmp olt fp128 %21, %22
  %24 = zext i1 %23 to i32
  %25 = load fp128, ptr %3, align 16
  %26 = load fp128, ptr %4, align 16
  %27 = fcmp ole fp128 %25, %26
  %28 = zext i1 %27 to i32
  %29 = load fp128, ptr %3, align 16
  %30 = load fp128, ptr %4, align 16
  %31 = fcmp ogt fp128 %29, %30
  %32 = zext i1 %31 to i32
  %33 = load fp128, ptr %3, align 16
  %34 = load fp128, ptr %4, align 16
  %35 = fcmp oge fp128 %33, %34
  %36 = zext i1 %35 to i32
  %37 = load fp128, ptr %3, align 16
  %38 = load fp128, ptr %4, align 16
  %39 = fcmp oeq fp128 %37, %38
  %40 = zext i1 %39 to i32
  %41 = load fp128, ptr %3, align 16
  %42 = load fp128, ptr %4, align 16
  %43 = fcmp une fp128 %41, %42
  %44 = zext i1 %43 to i32
  %45 = load fp128, ptr %3, align 16
  %46 = fptosi fp128 %45 to i64
  %47 = load fp128, ptr %4, align 16
  %48 = fptosi fp128 %47 to i32
  %49 = call i32 (ptr, ...) @printf(ptr noundef @.str.13, double noundef %8, double noundef %12, double noundef %16, double noundef %20, i32 noundef %24, i32 noundef %28, i32 noundef %32, i32 noundef %36, i32 noundef %40, i32 noundef %44, i64 noundef %46, i32 noundef %48)
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @h(half noundef %0, half noundef %1) #0 {
  %3 = alloca half, align 2
  %4 = alloca half, align 2
  store half %0, ptr %3, align 2
  store half %1, ptr %4, align 2
  %5 = load half, ptr %3, align 2
  %6 = fpext half %5 to float
  %7 = load half, ptr %4, align 2
  %8 = fpext half %7 to float
  %9 = fadd float %6, %8
  %10 = fptrunc float %9 to half
  %11 = fpext half %10 to double
  %12 = load half, ptr %3, align 2
  %13 = fpext half %12 to float
  %14 = load half, ptr %4, align 2
  %15 = fpext half %14 to float
  %16 = fsub float %13, %15
  %17 = fptrunc float %16 to half
  %18 = fpext half %17 to double
  %19 = load half, ptr %3, align 2
  %20 = fpext half %19 to float
  %21 = load half, ptr %4, align 2
  %22 = fpext half %21 to float
  %23 = fmul float %20, %22
  %24 = fptrunc float %23 to half
  %25 = fpext half %24 to double
  %26 = load half, ptr %3, align 2
  %27 = fpext half %26 to float
  %28 = load half, ptr %4, align 2
  %29 = fpext half %28 to float
  %30 = fdiv float %27, %29
  %31 = fptrunc float %30 to half
  %32 = fpext half %31 to double
  %33 = load half, ptr %3, align 2
  %34 = load half, ptr %4, align 2
  %35 = fcmp olt half %33, %34
  %36 = zext i1 %35 to i32
  %37 = load half, ptr %3, align 2
  %38 = load half, ptr %4, align 2
  %39 = fcmp oeq half %37, %38
  %40 = zext i1 %39 to i32
  %41 = call i32 (ptr, ...) @printf(ptr noundef @.str.14, double noundef %11, double noundef %18, double noundef %25, double noundef %32, i32 noundef %36, i32 noundef %40)
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local double @many(double noundef %0, float noundef %1, i32 noundef %2, double noundef %3, x86_fp80 noundef %4, float noundef %5, double noundef %6, double noundef %7, double noundef %8, double noundef %9, double noundef %10, i32 noundef %11, i32 noundef %12, i32 noundef %13, i32 noundef %14, i32 noundef %15, i32 noundef %16, x86_fp80 noundef %17) #0 {
  %19 = alloca double, align 8
  %20 = alloca float, align 4
  %21 = alloca i32, align 4
  %22 = alloca double, align 8
  %23 = alloca x86_fp80, align 16
  %24 = alloca float, align 4
  %25 = alloca double, align 8
  %26 = alloca double, align 8
  %27 = alloca double, align 8
  %28 = alloca double, align 8
  %29 = alloca double, align 8
  %30 = alloca i32, align 4
  %31 = alloca i32, align 4
  %32 = alloca i32, align 4
  %33 = alloca i32, align 4
  %34 = alloca i32, align 4
  %35 = alloca i32, align 4
  %36 = alloca x86_fp80, align 16
  store double %0, ptr %19, align 8
  store float %1, ptr %20, align 4
  store i32 %2, ptr %21, align 4
  store double %3, ptr %22, align 8
  store x86_fp80 %4, ptr %23, align 16
  store float %5, ptr %24, align 4
  store double %6, ptr %25, align 8
  store double %7, ptr %26, align 8
  store double %8, ptr %27, align 8
  store double %9, ptr %28, align 8
  store double %10, ptr %29, align 8
  store i32 %11, ptr %30, align 4
  store i32 %12, ptr %31, align 4
  store i32 %13, ptr %32, align 4
  store i32 %14, ptr %33, align 4
  store i32 %15, ptr %34, align 4
  store i32 %16, ptr %35, align 4
  store x86_fp80 %17, ptr %36, align 16
  %37 = load double, ptr %19, align 8
  %38 = load float, ptr %20, align 4
  %39 = load i32, ptr %21, align 4
  %40 = sitofp i32 %39 to float
  %41 = fmul float %38, %40
  %42 = fpext float %41 to double
  %43 = fadd double %37, %42
  %44 = load double, ptr %22, align 8
  %45 = call double @llvm.fmuladd.f64(double %44, double 2.000000e+00, double %43)
  %46 = fpext double %45 to x86_fp80
  %47 = load x86_fp80, ptr %23, align 16
  %48 = call x86_fp80 @llvm.fmuladd.f80(x86_fp80 %47, x86_fp80 0xK4000C000000000000000, x86_fp80 %46)
  %49 = load float, ptr %24, align 4
  %50 = fmul float %49, 4.000000e+00
  %51 = fpext float %50 to x86_fp80
  %52 = fadd x86_fp80 %48, %51
  %53 = load double, ptr %25, align 8
  %54 = fmul double %53, 5.000000e+00
  %55 = fpext double %54 to x86_fp80
  %56 = fadd x86_fp80 %52, %55
  %57 = load double, ptr %26, align 8
  %58 = fmul double %57, 6.000000e+00
  %59 = fpext double %58 to x86_fp80
  %60 = fadd x86_fp80 %56, %59
  %61 = load double, ptr %27, align 8
  %62 = fmul double %61, 7.000000e+00
  %63 = fpext double %62 to x86_fp80
  %64 = fadd x86_fp80 %60, %63
  %65 = load double, ptr %28, align 8
  %66 = fmul double %65, 8.000000e+00
  %67 = fpext double %66 to x86_fp80
  %68 = fadd x86_fp80 %64, %67
  %69 = load double, ptr %29, align 8
  %70 = fmul double %69, 9.000000e+00
  %71 = fpext double %70 to x86_fp80
  %72 = fadd x86_fp80 %68, %71
  %73 = load i32, ptr %30, align 4
  %74 = mul nsw i32 %73, 10
  %75 = sitofp i32 %74 to x86_fp80
  %76 = fadd x86_fp80 %72, %75
  %77 = load i32, ptr %31, align 4
  %78 = mul nsw i32 %77, 11
  %79 = sitofp i32 %78 to x86_fp80
  %80 = fadd x86_fp80 %76, %79
  %81 = load i32, ptr %32, align 4
  %82 = mul nsw i32 %81, 12
  %83 = sitofp i32 %82 to x86_fp80
  %84 = fadd x86_fp80 %80, %83
  %85 = load i32, ptr %33, align 4
  %86 = mul nsw i32 %85, 13
  %87 = sitofp i32 %86 to x86_fp80
  %88 = fadd x86_fp80 %84, %87
  %89 = load i32, ptr %34, align 4
  %90 = mul nsw i32 %89, 14
  %91 = sitofp i32 %90 to x86_fp80
  %92 = fadd x86_fp80 %88, %91
  %93 = load i32, ptr %35, align 4
  %94 = mul nsw i32 %93, 15
  %95 = sitofp i32 %94 to x86_fp80
  %96 = fadd x86_fp80 %92, %95
  %97 = load x86_fp80, ptr %36, align 16
  %98 = fadd x86_fp80 %96, %97
  %99 = fptrunc x86_fp80 %98 to double
  ret double %99
}

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare double @llvm.fmuladd.f64(double, double, double) #3

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare x86_fp80 @llvm.fmuladd.f80(x86_fp80, x86_fp80, x86_fp80) #3

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @main() #0 {
  %1 = alloca i32, align 4
  %2 = alloca [16 x double], align 16
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  %5 = alloca [9 x i64], align 16
  %6 = alloca i32, align 4
  store i32 0, ptr %1, align 4
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %2, ptr align 16 @__const.main.v, i64 128, i1 false)
  store i32 0, ptr %3, align 4
  br label %7

7:                                                ; preds = %103, %0
  %8 = load i32, ptr %3, align 4
  %9 = icmp slt i32 %8, 16
  br i1 %9, label %10, label %106

10:                                               ; preds = %7
  store i32 0, ptr %4, align 4
  br label %11

11:                                               ; preds = %99, %10
  %12 = load i32, ptr %4, align 4
  %13 = icmp slt i32 %12, 16
  br i1 %13, label %14, label %102

14:                                               ; preds = %11
  %15 = load i32, ptr %3, align 4
  %16 = sext i32 %15 to i64
  %17 = getelementptr inbounds [16 x double], ptr %2, i64 0, i64 %16
  %18 = load double, ptr %17, align 8
  %19 = load i32, ptr %4, align 4
  %20 = sext i32 %19 to i64
  %21 = getelementptr inbounds [16 x double], ptr %2, i64 0, i64 %20
  %22 = load double, ptr %21, align 8
  call void @f64(double noundef %18, double noundef %22)
  %23 = load i32, ptr %3, align 4
  %24 = sext i32 %23 to i64
  %25 = getelementptr inbounds [16 x double], ptr %2, i64 0, i64 %24
  %26 = load double, ptr %25, align 8
  %27 = fptrunc double %26 to float
  %28 = load i32, ptr %4, align 4
  %29 = sext i32 %28 to i64
  %30 = getelementptr inbounds [16 x double], ptr %2, i64 0, i64 %29
  %31 = load double, ptr %30, align 8
  %32 = fptrunc double %31 to float
  call void @f32(float noundef %27, float noundef %32)
  %33 = load i32, ptr %3, align 4
  %34 = sext i32 %33 to i64
  %35 = getelementptr inbounds [16 x double], ptr %2, i64 0, i64 %34
  %36 = load double, ptr %35, align 8
  %37 = load i32, ptr %3, align 4
  %38 = sext i32 %37 to i64
  %39 = getelementptr inbounds [16 x double], ptr %2, i64 0, i64 %38
  %40 = load double, ptr %39, align 8
  %41 = fcmp oeq double %36, %40
  br i1 %41, label %42, label %63

42:                                               ; preds = %14
  %43 = load i32, ptr %4, align 4
  %44 = sext i32 %43 to i64
  %45 = getelementptr inbounds [16 x double], ptr %2, i64 0, i64 %44
  %46 = load double, ptr %45, align 8
  %47 = load i32, ptr %4, align 4
  %48 = sext i32 %47 to i64
  %49 = getelementptr inbounds [16 x double], ptr %2, i64 0, i64 %48
  %50 = load double, ptr %49, align 8
  %51 = fcmp oeq double %46, %50
  br i1 %51, label %52, label %63

52:                                               ; preds = %42
  %53 = load i32, ptr %3, align 4
  %54 = sext i32 %53 to i64
  %55 = getelementptr inbounds [16 x double], ptr %2, i64 0, i64 %54
  %56 = load double, ptr %55, align 8
  %57 = fpext double %56 to x86_fp80
  %58 = load i32, ptr %4, align 4
  %59 = sext i32 %58 to i64
  %60 = getelementptr inbounds [16 x double], ptr %2, i64 0, i64 %59
  %61 = load double, ptr %60, align 8
  %62 = fpext double %61 to x86_fp80
  call void @f80(x86_fp80 noundef %57, x86_fp80 noundef %62)
  br label %63

63:                                               ; preds = %52, %42, %14
  %64 = load i32, ptr %3, align 4
  %65 = sext i32 %64 to i64
  %66 = getelementptr inbounds [16 x double], ptr %2, i64 0, i64 %65
  %67 = load double, ptr %66, align 8
  %68 = call double @llvm.fabs.f64(double %67)
  %69 = fcmp olt double %68, 1.000000e+15
  br i1 %69, label %70, label %88

70:                                               ; preds = %63
  %71 = load i32, ptr %4, align 4
  %72 = sext i32 %71 to i64
  %73 = getelementptr inbounds [16 x double], ptr %2, i64 0, i64 %72
  %74 = load double, ptr %73, align 8
  %75 = call double @llvm.fabs.f64(double %74)
  %76 = fcmp olt double %75, 1.000000e+09
  br i1 %76, label %77, label %88

77:                                               ; preds = %70
  %78 = load i32, ptr %3, align 4
  %79 = sext i32 %78 to i64
  %80 = getelementptr inbounds [16 x double], ptr %2, i64 0, i64 %79
  %81 = load double, ptr %80, align 8
  %82 = fpext double %81 to fp128
  %83 = load i32, ptr %4, align 4
  %84 = sext i32 %83 to i64
  %85 = getelementptr inbounds [16 x double], ptr %2, i64 0, i64 %84
  %86 = load double, ptr %85, align 8
  %87 = fpext double %86 to fp128
  call void @q(fp128 noundef %82, fp128 noundef %87)
  br label %88

88:                                               ; preds = %77, %70, %63
  %89 = load i32, ptr %3, align 4
  %90 = sext i32 %89 to i64
  %91 = getelementptr inbounds [16 x double], ptr %2, i64 0, i64 %90
  %92 = load double, ptr %91, align 8
  %93 = fptrunc double %92 to half
  %94 = load i32, ptr %4, align 4
  %95 = sext i32 %94 to i64
  %96 = getelementptr inbounds [16 x double], ptr %2, i64 0, i64 %95
  %97 = load double, ptr %96, align 8
  %98 = fptrunc double %97 to half
  call void @h(half noundef %93, half noundef %98)
  br label %99

99:                                               ; preds = %88
  %100 = load i32, ptr %4, align 4
  %101 = add nsw i32 %100, 1
  store i32 %101, ptr %4, align 4
  br label %11, !llvm.loop !6

102:                                              ; preds = %11
  br label %103

103:                                              ; preds = %102
  %104 = load i32, ptr %3, align 4
  %105 = add nsw i32 %104, 1
  store i32 %105, ptr %3, align 4
  br label %7, !llvm.loop !8

106:                                              ; preds = %7
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %5, ptr align 16 @__const.main.w, i64 72, i1 false)
  store i32 0, ptr %6, align 4
  br label %107

107:                                              ; preds = %139, %106
  %108 = load i32, ptr %6, align 4
  %109 = icmp slt i32 %108, 9
  br i1 %109, label %110, label %142

110:                                              ; preds = %107
  %111 = load i32, ptr %6, align 4
  %112 = sext i32 %111 to i64
  %113 = getelementptr inbounds [9 x i64], ptr %5, i64 0, i64 %112
  %114 = load i64, ptr %113, align 8
  %115 = load i32, ptr %6, align 4
  %116 = sext i32 %115 to i64
  %117 = getelementptr inbounds [9 x i64], ptr %5, i64 0, i64 %116
  %118 = load i64, ptr %117, align 8
  %119 = load i32, ptr %6, align 4
  %120 = sext i32 %119 to i64
  %121 = getelementptr inbounds [9 x i64], ptr %5, i64 0, i64 %120
  %122 = load i64, ptr %121, align 8
  %123 = trunc i64 %122 to i32
  %124 = load i32, ptr %6, align 4
  %125 = sext i32 %124 to i64
  %126 = getelementptr inbounds [9 x i64], ptr %5, i64 0, i64 %125
  %127 = load i64, ptr %126, align 8
  %128 = trunc i64 %127 to i32
  %129 = load i32, ptr %6, align 4
  %130 = sext i32 %129 to i64
  %131 = getelementptr inbounds [9 x i64], ptr %5, i64 0, i64 %130
  %132 = load i64, ptr %131, align 8
  %133 = trunc i64 %132 to i16
  %134 = load i32, ptr %6, align 4
  %135 = sext i32 %134 to i64
  %136 = getelementptr inbounds [9 x i64], ptr %5, i64 0, i64 %135
  %137 = load i64, ptr %136, align 8
  %138 = trunc i64 %137 to i8
  call void @conv(i64 noundef %114, i64 noundef %118, i32 noundef %123, i32 noundef %128, i16 noundef signext %133, i8 noundef zeroext %138)
  br label %139

139:                                              ; preds = %110
  %140 = load i32, ptr %6, align 4
  %141 = add nsw i32 %140, 1
  store i32 %141, ptr %6, align 4
  br label %107, !llvm.loop !9

142:                                              ; preds = %107
  %143 = call double @many(double noundef 1.000000e+00, float noundef 2.000000e+00, i32 noundef 3, double noundef 4.000000e+00, x86_fp80 noundef 0xK4001A000000000000000, float noundef 6.000000e+00, double noundef 7.000000e+00, double noundef 8.000000e+00, double noundef 9.000000e+00, double noundef 1.000000e+01, double noundef 1.100000e+01, i32 noundef 12, i32 noundef 13, i32 noundef 14, i32 noundef 15, i32 noundef 16, i32 noundef 17, x86_fp80 noundef 0xK40039400000000000000)
  %144 = call i32 (ptr, ...) @printf(ptr noundef @.str.15, double noundef %143)
  %145 = load i32, ptr %1, align 4
  ret i32 %145
}

; Function Attrs: nocallback nofree nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias nocapture writeonly, ptr noalias nocapture readonly, i64, i1 immarg) #4

attributes #0 = { noinline nounwind optnone uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nocallback nofree nosync nounwind speculatable willreturn memory(none) }
attributes #4 = { nocallback nofree nounwind willreturn memory(argmem: readwrite) }
attributes #5 = { nounwind }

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
