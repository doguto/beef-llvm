; Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
; under the Apache License v2.0 with LLVM Exceptions.
; See LICENSE for license information.
; SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception


target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

%struct.ld = type { x86_fp80 }
%struct.mix = type { i8, %struct.s3, i16 }
%struct.s3 = type { double, double }
%struct.big = type { [9 x i64] }
%struct.__va_list_tag = type { i32, i32, ptr, ptr }
%struct.s2 = type { i64, double }

@.str = private unnamed_addr constant [18 x i8] c"%d%d%d%d%d%d%d%d \00", align 1
@tls = dso_local thread_local global i32 5, align 4
@tls2 = internal thread_local global i64 7, align 8
@errno_like = dso_local thread_local global i32 0, align 4
@go.l = internal unnamed_addr constant [3 x ptr] [ptr blockaddress(@go, %3), ptr blockaddress(@go, %5), ptr blockaddress(@go, %8)], align 16
@.str.2 = private unnamed_addr constant [6 x i8] c"alpha\00", align 1
@.str.3 = private unnamed_addr constant [5 x i8] c"beta\00", align 1
@.str.4 = private unnamed_addr constant [6 x i8] c"gamma\00", align 1
@names = dso_local local_unnamed_addr global [3 x ptr] [ptr @.str.2, ptr @.str.3, ptr @.str.4], align 16
@init = dso_local local_unnamed_addr global [5 x i32] [i32 1, i32 2, i32 3, i32 0, i32 0], align 16
@.str.5 = private unnamed_addr constant [4 x i8] c"%d\0A\00", align 1
@.str.6 = private unnamed_addr constant [8 x i8] c"%ld %g\0A\00", align 1
@.str.7 = private unnamed_addr constant [7 x i8] c"%g %g\0A\00", align 1
@.str.8 = private unnamed_addr constant [13 x i8] c"%d %d %d %g\0A\00", align 1
@.str.9 = private unnamed_addr constant [9 x i8] c"%ld %ld\0A\00", align 1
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
@.str.18 = private unnamed_addr constant [19 x i8] c"%s %d %d %d %d %s\0A\00", align 1
@.str.19 = private unnamed_addr constant [6 x i8] c"hello\00", align 1

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local i32 @f1(i32 %0, i32 noundef %1) local_unnamed_addr #0 {
  %3 = add nsw i32 %1, %0
  ret i32 %3
}

; Function Attrs: mustprogress nocallback nofree nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias nocapture writeonly, ptr noalias nocapture readonly, i64, i1 immarg) #1

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local { i64, double } @f2(i64 %0, double %1, i64 %2, double %3) local_unnamed_addr #0 {
  %5 = add nsw i64 %2, %0
  %6 = fmul double %1, %3
  %7 = insertvalue { i64, double } poison, i64 %5, 0
  %8 = insertvalue { i64, double } %7, double %6, 1
  ret { i64, double } %8
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local { double, double } @f3(double %0, double %1, double %2, double %3) local_unnamed_addr #0 {
  %5 = fadd double %0, %3
  %6 = fsub double %1, %2
  %7 = insertvalue { double, double } poison, double %5, 0
  %8 = insertvalue { double, double } %7, double %6, 1
  ret { double, double } %8
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local { i64, i64 } @f4(i64 %0, i64 %1) local_unnamed_addr #0 {
  %3 = lshr i64 %1, 32
  %4 = trunc i64 %3 to i32
  %5 = add i64 %0, 1
  %6 = shl i64 %1, 1
  %7 = bitcast i32 %4 to float
  %8 = fmul float %7, 5.000000e-01
  %9 = bitcast float %8 to i32
  %10 = and i64 %0, -4294967296
  %11 = add i64 %10, -4294967296
  %12 = and i64 %5, 4294967295
  %13 = or disjoint i64 %11, %12
  %14 = insertvalue { i64, i64 } poison, i64 %13, 0
  %15 = zext i32 %9 to i64
  %16 = shl nuw i64 %15, 32
  %17 = and i64 %6, 4294967294
  %18 = or disjoint i64 %16, %17
  %19 = insertvalue { i64, i64 } %14, i64 %18, 1
  ret { i64, i64 } %19
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable
define dso_local void @f5(ptr dead_on_unwind noalias nocapture writable writeonly sret(%struct.big) align 8 %0, ptr nocapture noundef byval(%struct.big) align 8 %1, i32 noundef %2, ptr nocapture noundef readonly byval(%struct.big) align 8 %3) local_unnamed_addr #2 {
  %5 = sub nsw i32 8, %2
  %6 = sext i32 %5 to i64
  %7 = getelementptr inbounds [9 x i64], ptr %3, i64 0, i64 %6
  %8 = load i64, ptr %7, align 8, !tbaa !5
  %9 = sext i32 %2 to i64
  %10 = getelementptr inbounds [9 x i64], ptr %1, i64 0, i64 %9
  %11 = load i64, ptr %10, align 8, !tbaa !5
  %12 = add nsw i64 %11, %8
  store i64 %12, ptr %10, align 8, !tbaa !5
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 8 dereferenceable(72) %0, ptr noundef nonnull align 8 dereferenceable(72) %1, i64 72, i1 false), !tbaa.struct !9
  ret void
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local i56 @f6(i56 %0) local_unnamed_addr #0 {
  %2 = trunc i56 %0 to i32
  %3 = shl i32 %2, 16
  %4 = xor i32 %3, %2
  %5 = and i32 %4, -16777216
  %6 = zext i32 %5 to i56
  %7 = and i56 %0, -4278190081
  %8 = or disjoint i56 %7, %6
  ret i56 %8
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) uwtable
define dso_local x86_fp80 @f7(ptr nocapture noundef readonly byval(%struct.ld) align 16 %0) local_unnamed_addr #3 {
  %2 = load x86_fp80, ptr %0, align 16, !tbaa !11
  %3 = fmul x86_fp80 %2, 0xK3FFFC000000000000000
  ret x86_fp80 %3
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable
define dso_local void @f8(ptr dead_on_unwind noalias nocapture writable writeonly sret(%struct.mix) align 8 %0, i32 noundef %1, ptr nocapture noundef byval(%struct.mix) align 8 %2, i32 noundef %3) local_unnamed_addr #2 {
  %5 = load i8, ptr %2, align 8, !tbaa !14
  %6 = trunc i32 %1 to i8
  %7 = add i8 %5, %6
  store i8 %7, ptr %2, align 8, !tbaa !14
  %8 = getelementptr inbounds %struct.mix, ptr %2, i64 0, i32 2
  %9 = load i16, ptr %8, align 8, !tbaa !19
  %10 = trunc i32 %3 to i16
  %11 = add i16 %9, %10
  store i16 %11, ptr %8, align 8, !tbaa !19
  %12 = mul nsw i32 %3, %1
  %13 = sitofp i32 %12 to double
  %14 = getelementptr inbounds %struct.mix, ptr %2, i64 0, i32 1, i32 1
  store double %13, ptr %14, align 8, !tbaa !20
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 8 dereferenceable(32) %0, ptr noundef nonnull align 8 dereferenceable(32) %2, i64 32, i1 false), !tbaa.struct !21
  ret void
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local { i64, i64 } @i128(i32 noundef %0, i32 noundef %1, i32 noundef %2, i32 noundef %3, i32 noundef %4, i128 noundef %5, i64 noundef %6, i128 noundef %7) local_unnamed_addr #0 {
  %9 = sext i64 %6 to i128
  %10 = mul nsw i128 %9, %5
  %11 = sext i32 %0 to i128
  %12 = sext i32 %1 to i128
  %13 = sext i32 %2 to i128
  %14 = sext i32 %3 to i128
  %15 = sext i32 %4 to i128
  %16 = add nsw i128 %11, %13
  %17 = add nsw i128 %12, %14
  %18 = add nsw i128 %16, %15
  %19 = sub nsw i128 %17, %18
  %20 = add i128 %19, %7
  %21 = add i128 %20, %10
  %22 = trunc i128 %21 to i64
  %23 = lshr i128 %21, 64
  %24 = trunc i128 %23 to i64
  %25 = insertvalue { i64, i64 } poison, i64 %22, 0
  %26 = insertvalue { i64, i64 } %25, i64 %24, 1
  ret { i64, i64 } %26
}

; Function Attrs: nofree noinline nounwind uwtable
define dso_local double @va(ptr nocapture noundef readonly %0, ...) local_unnamed_addr #4 {
  %2 = alloca [1 x %struct.__va_list_tag], align 16
  %3 = alloca [1 x %struct.__va_list_tag], align 16
  call void @llvm.lifetime.start.p0(i64 24, ptr nonnull %2) #19
  call void @llvm.lifetime.start.p0(i64 24, ptr nonnull %3) #19
  call void @llvm.va_start(ptr nonnull %2)
  call void @llvm.va_copy(ptr nonnull %3, ptr nonnull %2)
  %4 = load i32, ptr %2, align 16
  %5 = getelementptr inbounds %struct.__va_list_tag, ptr %2, i64 0, i32 2
  %6 = getelementptr inbounds %struct.__va_list_tag, ptr %2, i64 0, i32 1
  %7 = getelementptr inbounds %struct.__va_list_tag, ptr %2, i64 0, i32 3
  %8 = load ptr, ptr %7, align 16
  %9 = load ptr, ptr %5, align 8
  %10 = load i32, ptr %6, align 4
  br label %11

11:                                               ; preds = %118, %1
  %12 = phi i32 [ %10, %1 ], [ %119, %118 ]
  %13 = phi ptr [ %9, %1 ], [ %120, %118 ]
  %14 = phi i32 [ %4, %1 ], [ %121, %118 ]
  %15 = phi double [ 0.000000e+00, %1 ], [ %122, %118 ]
  %16 = phi ptr [ %0, %1 ], [ %123, %118 ]
  %17 = load i8, ptr %16, align 1, !tbaa !10
  switch i8 %17, label %118 [
    i8 0, label %124
    i8 105, label %18
    i8 108, label %33
    i8 100, label %48
    i8 76, label %62
    i8 115, label %70
    i8 98, label %86
    i8 66, label %112
  ]

18:                                               ; preds = %11
  %19 = icmp ult i32 %14, 41
  br i1 %19, label %20, label %24

20:                                               ; preds = %18
  %21 = zext nneg i32 %14 to i64
  %22 = getelementptr i8, ptr %8, i64 %21
  %23 = add nuw nsw i32 %14, 8
  store i32 %23, ptr %2, align 16
  br label %26

24:                                               ; preds = %18
  %25 = getelementptr i8, ptr %13, i64 8
  store ptr %25, ptr %5, align 8
  br label %26

26:                                               ; preds = %24, %20
  %27 = phi ptr [ %13, %20 ], [ %25, %24 ]
  %28 = phi i32 [ %23, %20 ], [ %14, %24 ]
  %29 = phi ptr [ %22, %20 ], [ %13, %24 ]
  %30 = load i32, ptr %29, align 4
  %31 = sitofp i32 %30 to double
  %32 = fadd double %15, %31
  br label %118

33:                                               ; preds = %11
  %34 = icmp ult i32 %14, 41
  br i1 %34, label %35, label %39

35:                                               ; preds = %33
  %36 = zext nneg i32 %14 to i64
  %37 = getelementptr i8, ptr %8, i64 %36
  %38 = add nuw nsw i32 %14, 8
  store i32 %38, ptr %2, align 16
  br label %41

39:                                               ; preds = %33
  %40 = getelementptr i8, ptr %13, i64 8
  store ptr %40, ptr %5, align 8
  br label %41

41:                                               ; preds = %39, %35
  %42 = phi ptr [ %13, %35 ], [ %40, %39 ]
  %43 = phi i32 [ %38, %35 ], [ %14, %39 ]
  %44 = phi ptr [ %37, %35 ], [ %13, %39 ]
  %45 = load i64, ptr %44, align 8
  %46 = sitofp i64 %45 to double
  %47 = fadd double %15, %46
  br label %118

48:                                               ; preds = %11
  %49 = icmp ult i32 %12, 161
  br i1 %49, label %50, label %54

50:                                               ; preds = %48
  %51 = zext nneg i32 %12 to i64
  %52 = getelementptr i8, ptr %8, i64 %51
  %53 = add nuw nsw i32 %12, 16
  store i32 %53, ptr %6, align 4
  br label %56

54:                                               ; preds = %48
  %55 = getelementptr i8, ptr %13, i64 8
  store ptr %55, ptr %5, align 8
  br label %56

56:                                               ; preds = %54, %50
  %57 = phi i32 [ %53, %50 ], [ %12, %54 ]
  %58 = phi ptr [ %13, %50 ], [ %55, %54 ]
  %59 = phi ptr [ %52, %50 ], [ %13, %54 ]
  %60 = load double, ptr %59, align 8
  %61 = fadd double %15, %60
  br label %118

62:                                               ; preds = %11
  %63 = getelementptr inbounds i8, ptr %13, i64 15
  %64 = call align 16 ptr @llvm.ptrmask.p0.i64(ptr nonnull %63, i64 -16)
  %65 = getelementptr i8, ptr %64, i64 16
  store ptr %65, ptr %5, align 8
  %66 = load x86_fp80, ptr %64, align 16
  %67 = fpext double %15 to x86_fp80
  %68 = fadd x86_fp80 %66, %67
  %69 = fptrunc x86_fp80 %68 to double
  br label %118

70:                                               ; preds = %11
  %71 = icmp ult i32 %14, 41
  br i1 %71, label %72, label %76

72:                                               ; preds = %70
  %73 = zext nneg i32 %14 to i64
  %74 = getelementptr i8, ptr %8, i64 %73
  %75 = add nuw nsw i32 %14, 8
  store i32 %75, ptr %2, align 16
  br label %78

76:                                               ; preds = %70
  %77 = getelementptr i8, ptr %13, i64 8
  store ptr %77, ptr %5, align 8
  br label %78

78:                                               ; preds = %76, %72
  %79 = phi ptr [ %13, %72 ], [ %77, %76 ]
  %80 = phi i32 [ %75, %72 ], [ %14, %76 ]
  %81 = phi ptr [ %74, %72 ], [ %13, %76 ]
  %82 = load ptr, ptr %81, align 8
  %83 = call i64 @strlen(ptr noundef nonnull dereferenceable(1) %82) #20
  %84 = uitofp i64 %83 to double
  %85 = fadd double %15, %84
  br label %118

86:                                               ; preds = %11
  %87 = icmp ult i32 %14, 41
  %88 = icmp ult i32 %12, 161
  %89 = and i1 %87, %88
  br i1 %89, label %90, label %99

90:                                               ; preds = %86
  %91 = zext nneg i32 %14 to i64
  %92 = getelementptr i8, ptr %8, i64 %91
  %93 = zext nneg i32 %12 to i64
  %94 = getelementptr i8, ptr %8, i64 %93
  %95 = load i64, ptr %92, align 8
  %96 = load double, ptr %94, align 8
  %97 = add nuw nsw i32 %14, 8
  store i32 %97, ptr %2, align 16
  %98 = add nuw nsw i32 %12, 16
  store i32 %98, ptr %6, align 4
  br label %104

99:                                               ; preds = %86
  %100 = getelementptr inbounds i8, ptr %13, i64 8
  %101 = getelementptr i8, ptr %13, i64 16
  store ptr %101, ptr %5, align 8
  %102 = load double, ptr %100, align 8, !tbaa.struct !24
  %103 = load i64, ptr %13, align 8, !tbaa.struct !25
  br label %104

104:                                              ; preds = %99, %90
  %105 = phi i32 [ %98, %90 ], [ %12, %99 ]
  %106 = phi ptr [ %13, %90 ], [ %101, %99 ]
  %107 = phi i32 [ %97, %90 ], [ %14, %99 ]
  %108 = phi i64 [ %95, %90 ], [ %103, %99 ]
  %109 = phi double [ %96, %90 ], [ %102, %99 ]
  %110 = sitofp i64 %108 to double
  %111 = call double @llvm.fmuladd.f64(double %110, double %109, double %15)
  br label %118

112:                                              ; preds = %11
  %113 = getelementptr i8, ptr %13, i64 72
  store ptr %113, ptr %5, align 8
  %114 = getelementptr inbounds i8, ptr %13, i64 56
  %115 = load i64, ptr %114, align 8, !tbaa.struct !26
  %116 = sitofp i64 %115 to double
  %117 = fadd double %15, %116
  br label %118

118:                                              ; preds = %11, %26, %41, %56, %62, %78, %104, %112
  %119 = phi i32 [ %12, %112 ], [ %105, %104 ], [ %12, %78 ], [ %12, %62 ], [ %57, %56 ], [ %12, %41 ], [ %12, %26 ], [ %12, %11 ]
  %120 = phi ptr [ %113, %112 ], [ %106, %104 ], [ %79, %78 ], [ %65, %62 ], [ %58, %56 ], [ %42, %41 ], [ %27, %26 ], [ %13, %11 ]
  %121 = phi i32 [ %14, %112 ], [ %107, %104 ], [ %80, %78 ], [ %14, %62 ], [ %14, %56 ], [ %43, %41 ], [ %28, %26 ], [ %14, %11 ]
  %122 = phi double [ %117, %112 ], [ %111, %104 ], [ %85, %78 ], [ %69, %62 ], [ %61, %56 ], [ %47, %41 ], [ %32, %26 ], [ %15, %11 ]
  %123 = getelementptr inbounds i8, ptr %16, i64 1
  br label %11, !llvm.loop !27

124:                                              ; preds = %11
  call void @llvm.va_end(ptr nonnull %2)
  %125 = load i32, ptr %3, align 16
  %126 = icmp ult i32 %125, 41
  br i1 %126, label %127, label %133

127:                                              ; preds = %124
  %128 = getelementptr inbounds %struct.__va_list_tag, ptr %3, i64 0, i32 3
  %129 = load ptr, ptr %128, align 16
  %130 = zext nneg i32 %125 to i64
  %131 = getelementptr i8, ptr %129, i64 %130
  %132 = add nuw nsw i32 %125, 8
  store i32 %132, ptr %3, align 16
  br label %137

133:                                              ; preds = %124
  %134 = getelementptr inbounds %struct.__va_list_tag, ptr %3, i64 0, i32 2
  %135 = load ptr, ptr %134, align 8
  %136 = getelementptr i8, ptr %135, i64 8
  store ptr %136, ptr %134, align 8
  br label %137

137:                                              ; preds = %133, %127
  %138 = phi ptr [ %131, %127 ], [ %135, %133 ]
  %139 = load i32, ptr %138, align 4
  %140 = sitofp i32 %139 to double
  %141 = call double @llvm.fmuladd.f64(double %15, double 1.000000e+03, double %140)
  call void @llvm.va_end(ptr nonnull %3)
  call void @llvm.lifetime.end.p0(i64 24, ptr nonnull %3) #19
  call void @llvm.lifetime.end.p0(i64 24, ptr nonnull %2) #19
  ret double %141
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture) #5

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.va_start(ptr) #6

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.va_copy(ptr, ptr) #6

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare ptr @llvm.ptrmask.p0.i64(ptr, i64) #7

; Function Attrs: mustprogress nofree nounwind willreturn memory(argmem: read)
declare i64 @strlen(ptr nocapture noundef) local_unnamed_addr #8

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare double @llvm.fmuladd.f64(double, double, double) #7

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture) #5

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.va_end(ptr) #6

; Function Attrs: nofree noinline nosync nounwind memory(none) uwtable
define dso_local i64 @fib(i32 noundef %0) local_unnamed_addr #9 {
  %2 = icmp slt i32 %0, 2
  br i1 %2, label %3, label %8

3:                                                ; preds = %8, %1
  %4 = phi i64 [ 0, %1 ], [ %14, %8 ]
  %5 = phi i32 [ %0, %1 ], [ %13, %8 ]
  %6 = sext i32 %5 to i64
  %7 = add nsw i64 %4, %6
  ret i64 %7

8:                                                ; preds = %1, %8
  %9 = phi i32 [ %13, %8 ], [ %0, %1 ]
  %10 = phi i64 [ %14, %8 ], [ 0, %1 ]
  %11 = add nsw i32 %9, -1
  %12 = tail call i64 @fib(i32 noundef %11)
  %13 = add nsw i32 %9, -2
  %14 = add nsw i64 %12, %10
  %15 = icmp ult i32 %9, 4
  br i1 %15, label %3, label %8
}

; Function Attrs: nofree noinline nounwind uwtable
define dso_local i32 @dyn(i32 noundef %0) local_unnamed_addr #4 {
  %2 = zext i32 %0 to i64
  %3 = alloca i32, i64 %2, align 16
  %4 = mul nsw i32 %0, 3
  %5 = add nsw i32 %4, 1
  %6 = sext i32 %5 to i64
  %7 = alloca i8, i64 %6, align 16
  %8 = sext i32 %4 to i64
  call void @llvm.memset.p0.i64(ptr nonnull align 16 %7, i8 120, i64 %8, i1 false)
  %9 = getelementptr inbounds i8, ptr %7, i64 %8
  store i8 0, ptr %9, align 1, !tbaa !10
  %10 = icmp sgt i32 %0, 0
  br i1 %10, label %11, label %50

11:                                               ; preds = %1
  %12 = and i64 %2, 3
  %13 = icmp ult i32 %0, 4
  br i1 %13, label %16, label %14

14:                                               ; preds = %11
  %15 = and i64 %2, 2147483644
  br label %29

16:                                               ; preds = %29, %11
  %17 = phi i64 [ 0, %11 ], [ %47, %29 ]
  %18 = icmp eq i64 %12, 0
  br i1 %18, label %28, label %19

19:                                               ; preds = %16, %19
  %20 = phi i64 [ %25, %19 ], [ %17, %16 ]
  %21 = phi i64 [ %26, %19 ], [ 0, %16 ]
  %22 = mul nsw i64 %20, %20
  %23 = getelementptr inbounds i32, ptr %3, i64 %20
  %24 = trunc i64 %22 to i32
  store i32 %24, ptr %23, align 4, !tbaa !29
  %25 = add nuw nsw i64 %20, 1
  %26 = add i64 %21, 1
  %27 = icmp eq i64 %26, %12
  br i1 %27, label %28, label %19, !llvm.loop !31

28:                                               ; preds = %19, %16
  br i1 %10, label %53, label %50

29:                                               ; preds = %29, %14
  %30 = phi i64 [ 0, %14 ], [ %47, %29 ]
  %31 = phi i64 [ 0, %14 ], [ %48, %29 ]
  %32 = mul nsw i64 %30, %30
  %33 = getelementptr inbounds i32, ptr %3, i64 %30
  %34 = trunc i64 %32 to i32
  store i32 %34, ptr %33, align 16, !tbaa !29
  %35 = or disjoint i64 %30, 1
  %36 = mul nsw i64 %35, %35
  %37 = getelementptr inbounds i32, ptr %3, i64 %35
  %38 = trunc i64 %36 to i32
  store i32 %38, ptr %37, align 4, !tbaa !29
  %39 = or disjoint i64 %30, 2
  %40 = mul nsw i64 %39, %39
  %41 = getelementptr inbounds i32, ptr %3, i64 %39
  %42 = trunc i64 %40 to i32
  store i32 %42, ptr %41, align 8, !tbaa !29
  %43 = or disjoint i64 %30, 3
  %44 = mul nsw i64 %43, %43
  %45 = getelementptr inbounds i32, ptr %3, i64 %43
  %46 = trunc i64 %44 to i32
  store i32 %46, ptr %45, align 4, !tbaa !29
  %47 = add nuw nsw i64 %30, 4
  %48 = add i64 %31, 4
  %49 = icmp eq i64 %48, %15
  br i1 %49, label %16, label %29, !llvm.loop !33

50:                                               ; preds = %53, %1, %28
  %51 = phi i32 [ 0, %28 ], [ 0, %1 ], [ %69, %53 ]
  %52 = call i32 @puts(ptr nonnull dereferenceable(1) %7)
  ret i32 %51

53:                                               ; preds = %28, %53
  %54 = phi i64 [ %57, %53 ], [ 0, %28 ]
  %55 = phi i32 [ %69, %53 ], [ 0, %28 ]
  %56 = trunc i64 %54 to i32
  %57 = add nuw nsw i64 %54, 1
  %58 = trunc i64 %57 to i32
  %59 = tail call ptr @llvm.stacksave.p0()
  %60 = getelementptr inbounds i32, ptr %3, i64 %54
  %61 = load i32, ptr %60, align 4, !tbaa !29
  %62 = shl i32 %56, 24
  %63 = ashr exact i32 %62, 24
  %64 = getelementptr inbounds i8, ptr %7, i64 %54
  %65 = load i8, ptr %64, align 1, !tbaa !10
  %66 = sext i8 %65 to i32
  %67 = add i32 %63, %55
  %68 = add i32 %67, %61
  %69 = add i32 %68, %66
  %70 = add nuw nsw i32 %56, 2
  %71 = add nuw nsw i32 %56, 3
  %72 = add nuw nsw i32 %56, 4
  %73 = add nuw nsw i32 %56, 5
  %74 = add nuw nsw i32 %56, 6
  %75 = add nuw nsw i32 %56, 7
  %76 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %56, i32 noundef %58, i32 noundef %70, i32 noundef %71, i32 noundef %72, i32 noundef %73, i32 noundef %74, i32 noundef %75)
  tail call void @llvm.stackrestore.p0(ptr %59)
  %77 = icmp eq i64 %57, %2
  br i1 %77, label %50, label %53, !llvm.loop !34
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare ptr @llvm.stacksave.p0() #6

; Function Attrs: mustprogress nocallback nofree nounwind willreturn memory(argmem: write)
declare void @llvm.memset.p0.i64(ptr nocapture writeonly, i8, i64, i1 immarg) #10

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr nocapture noundef readonly, ...) local_unnamed_addr #11

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.stackrestore.p0(ptr) #6

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local noundef i32 @over() local_unnamed_addr #0 {
  ret i32 1
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(readwrite, inaccessiblemem: none) uwtable
define dso_local i32 @tl(i32 noundef %0) local_unnamed_addr #12 {
  %2 = tail call align 4 ptr @llvm.threadlocal.address.p0(ptr align 4 @tls)
  %3 = load i32, ptr %2, align 4, !tbaa !29
  %4 = add nsw i32 %3, %0
  store i32 %4, ptr %2, align 4, !tbaa !29
  %5 = sext i32 %0 to i64
  %6 = tail call align 8 ptr @llvm.threadlocal.address.p0(ptr align 8 @tls2)
  %7 = load i64, ptr %6, align 8, !tbaa !5
  %8 = mul nsw i64 %7, %5
  store i64 %8, ptr %6, align 8, !tbaa !5
  %9 = tail call align 4 ptr @llvm.threadlocal.address.p0(ptr align 4 @errno_like)
  store i32 %0, ptr %9, align 4, !tbaa !29
  %10 = load i32, ptr %2, align 4, !tbaa !29
  %11 = trunc i64 %8 to i32
  %12 = add i32 %11, %0
  %13 = add i32 %12, %10
  ret i32 %13
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare nonnull ptr @llvm.threadlocal.address.p0(ptr nonnull) #7

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local i32 @a1(i32 noundef %0) local_unnamed_addr #0 {
  %2 = add nsw i32 %0, 1
  ret i32 %2
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local i32 @a2(i32 noundef %0) local_unnamed_addr #0 {
  %2 = shl nsw i32 %0, 1
  ret i32 %2
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) uwtable
define dso_local i32 @cmp(ptr nocapture noundef readonly %0, ptr nocapture noundef readonly %1) #3 {
  %3 = load i32, ptr %0, align 4, !tbaa !29
  %4 = load i32, ptr %1, align 4, !tbaa !29
  %5 = sub nsw i32 %3, %4
  ret i32 %5
}

; Function Attrs: nofree noinline norecurse nosync nounwind memory(none) uwtable
define dso_local i32 @go(i32 noundef %0) #13 {
  %2 = srem i32 %0, 3
  br label %16

3:                                                ; preds = %16
  %4 = add nsw i32 %18, 1
  br label %5

5:                                                ; preds = %3, %16
  %6 = phi i32 [ %4, %3 ], [ %18, %16 ]
  %7 = add nsw i32 %6, 10
  br label %8

8:                                                ; preds = %5, %16
  %9 = phi i32 [ %7, %5 ], [ %18, %16 ]
  %10 = add nsw i32 %9, 100
  %11 = icmp sgt i32 %17, 5
  br i1 %11, label %12, label %15

12:                                               ; preds = %8
  %13 = add nsw i32 %17, -4
  %14 = urem i32 %13, 3
  br label %16

15:                                               ; preds = %8
  ret i32 %10

16:                                               ; preds = %12, %1
  %17 = phi i32 [ %0, %1 ], [ %13, %12 ]
  %18 = phi i32 [ 0, %1 ], [ %10, %12 ]
  %19 = phi i32 [ %2, %1 ], [ %14, %12 ]
  %20 = sext i32 %19 to i64
  %21 = getelementptr inbounds [3 x ptr], ptr @go.l, i64 0, i64 %20
  %22 = load ptr, ptr %21, align 8, !tbaa !35
  indirectbr ptr %22, [label %3, label %5, label %8]
}

; Function Attrs: nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #14 {
  %1 = alloca %struct.s2, align 8
  %2 = alloca %struct.big, align 8
  %3 = alloca %struct.big, align 8
  %4 = alloca %struct.big, align 8
  %5 = alloca %struct.mix, align 8
  %6 = alloca [20 x i32], align 16
  %7 = alloca [4 x [4 x double]], align 16
  %8 = alloca [300 x i8], align 16
  %9 = tail call i32 @f1(i32 3, i32 noundef 4)
  %10 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.5, i32 noundef %9)
  call void @llvm.lifetime.start.p0(i64 16, ptr nonnull %1) #19
  %11 = getelementptr inbounds { i64, double }, ptr %1, i64 0, i32 1
  %12 = tail call { i64, double } @f2(i64 3, double 2.500000e+00, i64 5, double 1.500000e+00)
  %13 = extractvalue { i64, double } %12, 0
  %14 = extractvalue { i64, double } %12, 1
  store i64 %13, ptr %1, align 8, !tbaa.struct !25
  store double %14, ptr %11, align 8, !tbaa.struct !24
  %15 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.6, i64 noundef %13, double noundef %14)
  %16 = tail call { double, double } @f3(double 1.000000e+00, double 2.000000e+00, double 3.000000e+00, double 4.000000e+00)
  %17 = extractvalue { double, double } %16, 0
  %18 = extractvalue { double, double } %16, 1
  %19 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.7, double noundef %17, double noundef %18)
  %20 = tail call { i64, i64 } @f4(i64 8589934593, i64 4647714815446351875)
  %21 = extractvalue { i64, i64 } %20, 0
  %22 = extractvalue { i64, i64 } %20, 1
  %23 = trunc i64 %22 to i32
  %24 = lshr i64 %22, 32
  %25 = trunc i64 %24 to i32
  %26 = trunc i64 %21 to i32
  %27 = lshr i64 %21, 32
  %28 = trunc i64 %27 to i32
  %29 = bitcast i32 %25 to float
  %30 = fpext float %29 to double
  %31 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.8, i32 noundef %26, i32 noundef %28, i32 noundef %23, double noundef %30)
  call void @llvm.lifetime.start.p0(i64 72, ptr nonnull %2) #19
  call void @llvm.lifetime.start.p0(i64 72, ptr nonnull %3) #19
  store i64 0, ptr %2, align 8, !tbaa !5
  store i64 0, ptr %3, align 8, !tbaa !5
  %32 = getelementptr inbounds [9 x i64], ptr %2, i64 0, i64 1
  store i64 1, ptr %32, align 8, !tbaa !5
  %33 = getelementptr inbounds [9 x i64], ptr %3, i64 0, i64 1
  store i64 100, ptr %33, align 8, !tbaa !5
  %34 = getelementptr inbounds [9 x i64], ptr %2, i64 0, i64 2
  store i64 2, ptr %34, align 8, !tbaa !5
  %35 = getelementptr inbounds [9 x i64], ptr %3, i64 0, i64 2
  store i64 200, ptr %35, align 8, !tbaa !5
  %36 = getelementptr inbounds [9 x i64], ptr %2, i64 0, i64 3
  store i64 3, ptr %36, align 8, !tbaa !5
  %37 = getelementptr inbounds [9 x i64], ptr %3, i64 0, i64 3
  store i64 300, ptr %37, align 8, !tbaa !5
  %38 = getelementptr inbounds [9 x i64], ptr %2, i64 0, i64 4
  store i64 4, ptr %38, align 8, !tbaa !5
  %39 = getelementptr inbounds [9 x i64], ptr %3, i64 0, i64 4
  store i64 400, ptr %39, align 8, !tbaa !5
  %40 = getelementptr inbounds [9 x i64], ptr %2, i64 0, i64 5
  store i64 5, ptr %40, align 8, !tbaa !5
  %41 = getelementptr inbounds [9 x i64], ptr %3, i64 0, i64 5
  store i64 500, ptr %41, align 8, !tbaa !5
  %42 = getelementptr inbounds [9 x i64], ptr %2, i64 0, i64 6
  store i64 6, ptr %42, align 8, !tbaa !5
  %43 = getelementptr inbounds [9 x i64], ptr %3, i64 0, i64 6
  store i64 600, ptr %43, align 8, !tbaa !5
  %44 = getelementptr inbounds [9 x i64], ptr %2, i64 0, i64 7
  store i64 7, ptr %44, align 8, !tbaa !5
  %45 = getelementptr inbounds [9 x i64], ptr %3, i64 0, i64 7
  store i64 700, ptr %45, align 8, !tbaa !5
  %46 = getelementptr inbounds [9 x i64], ptr %2, i64 0, i64 8
  store i64 8, ptr %46, align 8, !tbaa !5
  %47 = getelementptr inbounds [9 x i64], ptr %3, i64 0, i64 8
  store i64 800, ptr %47, align 8, !tbaa !5
  call void @llvm.lifetime.start.p0(i64 72, ptr nonnull %4) #19
  call void @f5(ptr dead_on_unwind nonnull writable sret(%struct.big) align 8 %4, ptr noundef nonnull byval(%struct.big) align 8 %2, i32 noundef 2, ptr noundef nonnull byval(%struct.big) align 8 %3)
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 8 dereferenceable(72) %2, ptr noundef nonnull align 8 dereferenceable(72) %4, i64 72, i1 false), !tbaa.struct !9
  call void @llvm.lifetime.end.p0(i64 72, ptr nonnull %4) #19
  %48 = load i64, ptr %34, align 8, !tbaa !5
  %49 = load i64, ptr %46, align 8, !tbaa !5
  %50 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.9, i64 noundef %48, i64 noundef %49)
  %51 = tail call i56 @f6(i56 112585661964897)
  %52 = trunc i56 %51 to i32
  %53 = ashr i32 %52, 24
  %54 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.5, i32 noundef %53)
  %55 = tail call x86_fp80 @f7(ptr noundef nonnull byval(%struct.ld) align 16 @__const.main.l)
  %56 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.10, x86_fp80 noundef %55)
  call void @llvm.lifetime.start.p0(i64 32, ptr nonnull %5) #19
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 8 dereferenceable(32) %5, ptr noundef nonnull align 8 dereferenceable(32) @__const.main.m, i64 32, i1 false)
  call void @f8(ptr dead_on_unwind nonnull writable sret(%struct.mix) align 8 %5, i32 noundef 5, ptr noundef nonnull byval(%struct.mix) align 8 @__const.main.m, i32 noundef 6)
  %57 = load i8, ptr %5, align 8, !tbaa !14
  %58 = sext i8 %57 to i32
  %59 = getelementptr inbounds %struct.mix, ptr %5, i64 0, i32 1
  %60 = load double, ptr %59, align 8, !tbaa !37
  %61 = getelementptr inbounds %struct.mix, ptr %5, i64 0, i32 1, i32 1
  %62 = load double, ptr %61, align 8, !tbaa !20
  %63 = getelementptr inbounds %struct.mix, ptr %5, i64 0, i32 2
  %64 = load i16, ptr %63, align 8, !tbaa !19
  %65 = sext i16 %64 to i32
  %66 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.11, i32 noundef %58, double noundef %60, double noundef %62, i32 noundef %65)
  %67 = tail call { i64, i64 } @i128(i32 noundef 1, i32 noundef 2, i32 noundef 3, i32 noundef 4, i32 noundef 5, i128 noundef 8264141345021879123977, i64 noundef 11, i128 noundef -13)
  %68 = extractvalue { i64, i64 } %67, 0
  %69 = extractvalue { i64, i64 } %67, 1
  %70 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.12, i64 noundef %69, i64 noundef %68)
  %71 = tail call double (ptr, ...) @va(ptr noundef nonnull @.str.14, i32 noundef 1, i32 noundef 2, i32 noundef 3, i32 noundef 4, i32 noundef 5, i32 noundef 6, i32 noundef 7, double noundef 1.000000e+00, double noundef 2.000000e+00, double noundef 3.000000e+00, double noundef 4.000000e+00, double noundef 5.000000e+00, double noundef 6.000000e+00, double noundef 7.000000e+00, double noundef 8.000000e+00, double noundef 9.000000e+00, i64 noundef 10, x86_fp80 noundef 0xK4000A000000000000000, ptr noundef nonnull @.str.15, ptr noundef nonnull byval(%struct.s2) align 8 %1, ptr noundef nonnull byval(%struct.big) align 8 %2, i32 noundef 3)
  %72 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.13, double noundef %71)
  %73 = tail call i64 @fib(i32 noundef 20)
  %74 = tail call i32 @dyn(i32 noundef 5)
  %75 = tail call i32 @over(), !range !38
  %76 = tail call i32 @tl(i32 noundef 3)
  %77 = tail call i32 @tl(i32 noundef 4)
  %78 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.16, i64 noundef %73, i32 noundef %74, i32 noundef %75, i32 noundef %76, i32 noundef %77)
  %79 = tail call i32 @a1(i32 noundef 10) #19
  %80 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %79)
  %81 = tail call i32 @a2(i32 noundef 10) #19
  %82 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %81)
  %83 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %79)
  call void @llvm.lifetime.start.p0(i64 80, ptr nonnull %6) #19
  tail call void @srand(i32 noundef 3) #19
  br label %179

84:                                               ; preds = %179
  call void @qsort(ptr noundef nonnull %6, i64 noundef 20, i64 noundef 4, ptr noundef nonnull @cmp) #19
  %85 = load i32, ptr %6, align 16, !tbaa !29
  %86 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %85)
  %87 = getelementptr inbounds [20 x i32], ptr %6, i64 0, i64 1
  %88 = load i32, ptr %87, align 4, !tbaa !29
  %89 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %88)
  %90 = getelementptr inbounds [20 x i32], ptr %6, i64 0, i64 2
  %91 = load i32, ptr %90, align 8, !tbaa !29
  %92 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %91)
  %93 = getelementptr inbounds [20 x i32], ptr %6, i64 0, i64 3
  %94 = load i32, ptr %93, align 4, !tbaa !29
  %95 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %94)
  %96 = getelementptr inbounds [20 x i32], ptr %6, i64 0, i64 4
  %97 = load i32, ptr %96, align 16, !tbaa !29
  %98 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %97)
  %99 = getelementptr inbounds [20 x i32], ptr %6, i64 0, i64 5
  %100 = load i32, ptr %99, align 4, !tbaa !29
  %101 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %100)
  %102 = getelementptr inbounds [20 x i32], ptr %6, i64 0, i64 6
  %103 = load i32, ptr %102, align 8, !tbaa !29
  %104 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %103)
  %105 = getelementptr inbounds [20 x i32], ptr %6, i64 0, i64 7
  %106 = load i32, ptr %105, align 4, !tbaa !29
  %107 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %106)
  %108 = getelementptr inbounds [20 x i32], ptr %6, i64 0, i64 8
  %109 = load i32, ptr %108, align 16, !tbaa !29
  %110 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %109)
  %111 = getelementptr inbounds [20 x i32], ptr %6, i64 0, i64 9
  %112 = load i32, ptr %111, align 4, !tbaa !29
  %113 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %112)
  %114 = getelementptr inbounds [20 x i32], ptr %6, i64 0, i64 10
  %115 = load i32, ptr %114, align 8, !tbaa !29
  %116 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %115)
  %117 = getelementptr inbounds [20 x i32], ptr %6, i64 0, i64 11
  %118 = load i32, ptr %117, align 4, !tbaa !29
  %119 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %118)
  %120 = getelementptr inbounds [20 x i32], ptr %6, i64 0, i64 12
  %121 = load i32, ptr %120, align 16, !tbaa !29
  %122 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %121)
  %123 = getelementptr inbounds [20 x i32], ptr %6, i64 0, i64 13
  %124 = load i32, ptr %123, align 4, !tbaa !29
  %125 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %124)
  %126 = getelementptr inbounds [20 x i32], ptr %6, i64 0, i64 14
  %127 = load i32, ptr %126, align 8, !tbaa !29
  %128 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %127)
  %129 = getelementptr inbounds [20 x i32], ptr %6, i64 0, i64 15
  %130 = load i32, ptr %129, align 4, !tbaa !29
  %131 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %130)
  %132 = getelementptr inbounds [20 x i32], ptr %6, i64 0, i64 16
  %133 = load i32, ptr %132, align 16, !tbaa !29
  %134 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %133)
  %135 = getelementptr inbounds [20 x i32], ptr %6, i64 0, i64 17
  %136 = load i32, ptr %135, align 4, !tbaa !29
  %137 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %136)
  %138 = getelementptr inbounds [20 x i32], ptr %6, i64 0, i64 18
  %139 = load i32, ptr %138, align 8, !tbaa !29
  %140 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %139)
  %141 = getelementptr inbounds [20 x i32], ptr %6, i64 0, i64 19
  %142 = load i32, ptr %141, align 4, !tbaa !29
  %143 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %142)
  %144 = call i32 @go(i32 noundef 0)
  %145 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %144)
  %146 = call i32 @go(i32 noundef 1)
  %147 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %146)
  %148 = call i32 @go(i32 noundef 2)
  %149 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %148)
  %150 = call i32 @go(i32 noundef 3)
  %151 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %150)
  %152 = call i32 @go(i32 noundef 4)
  %153 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %152)
  %154 = call i32 @go(i32 noundef 5)
  %155 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %154)
  %156 = call i32 @go(i32 noundef 6)
  %157 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %156)
  %158 = call i32 @go(i32 noundef 7)
  %159 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %158)
  %160 = call i32 @go(i32 noundef 8)
  %161 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %160)
  %162 = call i32 @go(i32 noundef 9)
  %163 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %162)
  %164 = call i32 @go(i32 noundef 10)
  %165 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %164)
  %166 = call i32 @go(i32 noundef 11)
  %167 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i32 noundef %166)
  %168 = load ptr, ptr getelementptr inbounds ([3 x ptr], ptr @names, i64 0, i64 1), align 8, !tbaa !35
  %169 = load i32, ptr getelementptr inbounds ([5 x i32], ptr @init, i64 0, i64 1), align 4, !tbaa !29
  %170 = load i32, ptr getelementptr inbounds ([5 x i32], ptr @init, i64 0, i64 2), align 8, !tbaa !29
  %171 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.18, ptr noundef %168, i32 noundef 3, i32 noundef %169, i32 noundef %170, i32 noundef 3, ptr noundef nonnull @.str.19)
  call void @llvm.lifetime.start.p0(i64 128, ptr nonnull %7) #19
  store <2 x double> <double 5.000000e-01, double 5.000000e-01>, ptr %7, align 16, !tbaa !22
  %172 = getelementptr inbounds [4 x [4 x double]], ptr %7, i64 0, i64 0, i64 2
  store <2 x double> <double 5.000000e-01, double 5.000000e-01>, ptr %172, align 16, !tbaa !22
  %173 = getelementptr inbounds [4 x [4 x double]], ptr %7, i64 0, i64 1, i64 0
  store <2 x double> <double 5.000000e-01, double 1.500000e+00>, ptr %173, align 16, !tbaa !22
  %174 = getelementptr inbounds [4 x [4 x double]], ptr %7, i64 0, i64 1, i64 2
  store <2 x double> <double 2.500000e+00, double 3.500000e+00>, ptr %174, align 16, !tbaa !22
  %175 = getelementptr inbounds [4 x [4 x double]], ptr %7, i64 0, i64 2, i64 0
  store <2 x double> <double 5.000000e-01, double 2.500000e+00>, ptr %175, align 16, !tbaa !22
  %176 = getelementptr inbounds [4 x [4 x double]], ptr %7, i64 0, i64 2, i64 2
  store <2 x double> <double 4.500000e+00, double 6.500000e+00>, ptr %176, align 16, !tbaa !22
  %177 = getelementptr inbounds [4 x [4 x double]], ptr %7, i64 0, i64 3, i64 0
  store <2 x double> <double 5.000000e-01, double 3.500000e+00>, ptr %177, align 16, !tbaa !22
  %178 = getelementptr inbounds [4 x [4 x double]], ptr %7, i64 0, i64 3, i64 2
  store <2 x double> <double 6.500000e+00, double 9.500000e+00>, ptr %178, align 16, !tbaa !22
  br label %186

179:                                              ; preds = %0, %179
  %180 = phi i64 [ 0, %0 ], [ %184, %179 ]
  %181 = tail call i32 @rand() #19
  %182 = srem i32 %181, 100
  %183 = getelementptr inbounds [20 x i32], ptr %6, i64 0, i64 %180
  store i32 %182, ptr %183, align 4, !tbaa !29
  %184 = add nuw nsw i64 %180, 1
  %185 = icmp eq i64 %184, 20
  br i1 %185, label %84, label %179, !llvm.loop !39

186:                                              ; preds = %84, %186
  %187 = phi i64 [ 0, %84 ], [ %213, %186 ]
  %188 = phi double [ 0.000000e+00, %84 ], [ %212, %186 ]
  %189 = getelementptr inbounds [4 x [4 x double]], ptr %7, i64 0, i64 %187, i64 0
  %190 = load double, ptr %189, align 16, !tbaa !22
  %191 = call double @llvm.fmuladd.f64(double %190, double 5.000000e-01, double %188)
  %192 = getelementptr inbounds [4 x [4 x double]], ptr %7, i64 0, i64 %187, i64 1
  %193 = load double, ptr %192, align 8, !tbaa !22
  %194 = call double @llvm.fmuladd.f64(double %193, double 5.000000e-01, double %191)
  %195 = getelementptr inbounds [4 x [4 x double]], ptr %7, i64 0, i64 %187, i64 2
  %196 = load double, ptr %195, align 16, !tbaa !22
  %197 = call double @llvm.fmuladd.f64(double %196, double 5.000000e-01, double %194)
  %198 = getelementptr inbounds [4 x [4 x double]], ptr %7, i64 0, i64 %187, i64 3
  %199 = load double, ptr %198, align 8, !tbaa !22
  %200 = call double @llvm.fmuladd.f64(double %199, double 5.000000e-01, double %197)
  %201 = call double @llvm.fmuladd.f64(double %190, double 5.000000e-01, double %200)
  %202 = call double @llvm.fmuladd.f64(double %193, double 1.500000e+00, double %201)
  %203 = call double @llvm.fmuladd.f64(double %196, double 2.500000e+00, double %202)
  %204 = call double @llvm.fmuladd.f64(double %199, double 3.500000e+00, double %203)
  %205 = call double @llvm.fmuladd.f64(double %190, double 5.000000e-01, double %204)
  %206 = call double @llvm.fmuladd.f64(double %193, double 2.500000e+00, double %205)
  %207 = call double @llvm.fmuladd.f64(double %196, double 4.500000e+00, double %206)
  %208 = call double @llvm.fmuladd.f64(double %199, double 6.500000e+00, double %207)
  %209 = call double @llvm.fmuladd.f64(double %190, double 5.000000e-01, double %208)
  %210 = call double @llvm.fmuladd.f64(double %193, double 3.500000e+00, double %209)
  %211 = call double @llvm.fmuladd.f64(double %196, double 6.500000e+00, double %210)
  %212 = call double @llvm.fmuladd.f64(double %199, double 9.500000e+00, double %211)
  %213 = add nuw nsw i64 %187, 1
  %214 = icmp eq i64 %213, 4
  br i1 %214, label %215, label %186, !llvm.loop !40

215:                                              ; preds = %186
  %216 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.13, double noundef %212)
  call void @llvm.lifetime.start.p0(i64 300, ptr nonnull %8) #19
  call void @llvm.memset.p0.i64(ptr noundef nonnull align 16 dereferenceable(300) %8, i8 7, i64 300, i1 false)
  %217 = getelementptr inbounds i8, ptr %8, i64 3
  %218 = getelementptr inbounds i8, ptr %8, i64 100
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 1 dereferenceable(150) %217, ptr noundef nonnull align 4 dereferenceable(150) %218, i64 150, i1 false)
  %219 = getelementptr inbounds i8, ptr %8, i64 1
  call void @llvm.memmove.p0.p0.i64(ptr noundef nonnull align 1 dereferenceable(200) %219, ptr noundef nonnull align 16 dereferenceable(200) %8, i64 200, i1 false)
  br label %220

220:                                              ; preds = %220, %215
  %221 = phi i64 [ 0, %215 ], [ %236, %220 ]
  %222 = phi <4 x i32> [ zeroinitializer, %215 ], [ %234, %220 ]
  %223 = phi <4 x i32> [ zeroinitializer, %215 ], [ %235, %220 ]
  %224 = phi <4 x i32> [ <i32 0, i32 1, i32 2, i32 3>, %215 ], [ %237, %220 ]
  %225 = add <4 x i32> %224, <i32 4, i32 4, i32 4, i32 4>
  %226 = getelementptr inbounds [300 x i8], ptr %8, i64 0, i64 %221
  %227 = getelementptr inbounds i8, ptr %226, i64 4
  %228 = load <4 x i8>, ptr %226, align 8, !tbaa !10
  %229 = load <4 x i8>, ptr %227, align 4, !tbaa !10
  %230 = sext <4 x i8> %228 to <4 x i32>
  %231 = sext <4 x i8> %229 to <4 x i32>
  %232 = mul nsw <4 x i32> %224, %230
  %233 = mul nsw <4 x i32> %225, %231
  %234 = add <4 x i32> %232, %222
  %235 = add <4 x i32> %233, %223
  %236 = add nuw i64 %221, 8
  %237 = add <4 x i32> %224, <i32 8, i32 8, i32 8, i32 8>
  %238 = icmp eq i64 %236, 296
  br i1 %238, label %239, label %220, !llvm.loop !41

239:                                              ; preds = %220
  %240 = add <4 x i32> %235, %234
  %241 = call i32 @llvm.vector.reduce.add.v4i32(<4 x i32> %240)
  %242 = getelementptr inbounds [300 x i8], ptr %8, i64 0, i64 296
  %243 = load i8, ptr %242, align 8, !tbaa !10
  %244 = sext i8 %243 to i32
  %245 = mul nsw i32 %244, 296
  %246 = add nsw i32 %245, %241
  %247 = getelementptr inbounds [300 x i8], ptr %8, i64 0, i64 297
  %248 = load i8, ptr %247, align 1, !tbaa !10
  %249 = sext i8 %248 to i32
  %250 = mul nsw i32 %249, 297
  %251 = add nsw i32 %250, %246
  %252 = getelementptr inbounds [300 x i8], ptr %8, i64 0, i64 298
  %253 = load i8, ptr %252, align 2, !tbaa !10
  %254 = sext i8 %253 to i32
  %255 = mul nsw i32 %254, 298
  %256 = add nsw i32 %255, %251
  %257 = getelementptr inbounds [300 x i8], ptr %8, i64 0, i64 299
  %258 = load i8, ptr %257, align 1, !tbaa !10
  %259 = sext i8 %258 to i32
  %260 = mul nsw i32 %259, 299
  %261 = add nsw i32 %260, %256
  %262 = call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.5, i32 noundef %261)
  %263 = and i32 %261, 15
  call void @llvm.lifetime.end.p0(i64 300, ptr nonnull %8) #19
  call void @llvm.lifetime.end.p0(i64 128, ptr nonnull %7) #19
  call void @llvm.lifetime.end.p0(i64 80, ptr nonnull %6) #19
  call void @llvm.lifetime.end.p0(i64 32, ptr nonnull %5) #19
  call void @llvm.lifetime.end.p0(i64 72, ptr nonnull %3) #19
  call void @llvm.lifetime.end.p0(i64 72, ptr nonnull %2) #19
  call void @llvm.lifetime.end.p0(i64 16, ptr nonnull %1) #19
  ret i32 %263
}

; Function Attrs: nounwind
declare void @srand(i32 noundef) local_unnamed_addr #15

; Function Attrs: nounwind
declare i32 @rand() local_unnamed_addr #15

; Function Attrs: nofree
declare void @qsort(ptr noundef, i64 noundef, i64 noundef, ptr nocapture noundef) local_unnamed_addr #16

; Function Attrs: mustprogress nocallback nofree nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memmove.p0.p0.i64(ptr nocapture writeonly, ptr nocapture readonly, i64, i1 immarg) #1

; Function Attrs: nofree nounwind
declare noundef i32 @puts(ptr nocapture noundef readonly) local_unnamed_addr #17

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.vector.reduce.add.v4i32(<4 x i32>) #18

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nofree noinline nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #6 = { mustprogress nocallback nofree nosync nounwind willreturn }
attributes #7 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) }
attributes #8 = { mustprogress nofree nounwind willreturn memory(argmem: read) "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #9 = { nofree noinline nosync nounwind memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #10 = { mustprogress nocallback nofree nounwind willreturn memory(argmem: write) }
attributes #11 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #12 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(readwrite, inaccessiblemem: none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #13 = { nofree noinline norecurse nosync nounwind memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #14 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #15 = { nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #16 = { nofree "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #17 = { nofree nounwind }
attributes #18 = { nocallback nofree nosync nounwind speculatable willreturn memory(none) }
attributes #19 = { nounwind }
attributes #20 = { nounwind willreturn memory(read) }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 1, !"wchar_size", i32 4}
!1 = !{i32 8, !"PIC Level", i32 2}
!2 = !{i32 7, !"PIE Level", i32 2}
!3 = !{i32 7, !"uwtable", i32 2}
!4 = !{!"Ubuntu clang version 18.1.3 (1ubuntu1)"}
!5 = !{!6, !6, i64 0}
!6 = !{!"long", !7, i64 0}
!7 = !{!"omnipotent char", !8, i64 0}
!8 = !{!"Simple C/C++ TBAA"}
!9 = !{i64 0, i64 72, !10}
!10 = !{!7, !7, i64 0}
!11 = !{!12, !13, i64 0}
!12 = !{!"ld", !13, i64 0}
!13 = !{!"long double", !7, i64 0}
!14 = !{!15, !7, i64 0}
!15 = !{!"mix", !7, i64 0, !16, i64 8, !18, i64 24}
!16 = !{!"s3", !17, i64 0, !17, i64 8}
!17 = !{!"double", !7, i64 0}
!18 = !{!"short", !7, i64 0}
!19 = !{!15, !18, i64 24}
!20 = !{!15, !17, i64 16}
!21 = !{i64 0, i64 1, !10, i64 8, i64 8, !22, i64 16, i64 8, !22, i64 24, i64 2, !23}
!22 = !{!17, !17, i64 0}
!23 = !{!18, !18, i64 0}
!24 = !{i64 0, i64 8, !22}
!25 = !{i64 0, i64 8, !5, i64 8, i64 8, !22}
!26 = !{i64 0, i64 16, !10}
!27 = distinct !{!27, !28}
!28 = !{!"llvm.loop.mustprogress"}
!29 = !{!30, !30, i64 0}
!30 = !{!"int", !7, i64 0}
!31 = distinct !{!31, !32}
!32 = !{!"llvm.loop.unroll.disable"}
!33 = distinct !{!33, !28}
!34 = distinct !{!34, !28}
!35 = !{!36, !36, i64 0}
!36 = !{!"any pointer", !7, i64 0}
!37 = !{!15, !17, i64 8}
!38 = !{i32 -128, i32 318}
!39 = distinct !{!39, !28}
!40 = distinct !{!40, !28}
!41 = distinct !{!41, !28, !42, !43}
!42 = !{!"llvm.loop.isvectorized", i32 1}
!43 = !{!"llvm.loop.unroll.runtime.disable"}
