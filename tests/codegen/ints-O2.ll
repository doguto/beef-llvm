; Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
; under the Apache License v2.0 with LLVM Exceptions.
; See LICENSE for license information.
; SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception


target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

%struct.bf = type { i48 }

@.str = private unnamed_addr constant [15 x i8] c"int8_t %d %d :\00", align 1
@.str.1 = private unnamed_addr constant [10 x i8] c"%d %d %d \00", align 1
@.str.2 = private unnamed_addr constant [7 x i8] c"%d %d \00", align 1
@.str.3 = private unnamed_addr constant [13 x i8] c"%d %d %d %d \00", align 1
@.str.4 = private unnamed_addr constant [14 x i8] c"%d%d%d%d%d%d\0A\00", align 1
@.str.5 = private unnamed_addr constant [16 x i8] c"uint8_t %u %u :\00", align 1
@.str.6 = private unnamed_addr constant [10 x i8] c"%u %u %u \00", align 1
@.str.7 = private unnamed_addr constant [7 x i8] c"%u %u \00", align 1
@.str.8 = private unnamed_addr constant [13 x i8] c"%u %u %u %u \00", align 1
@.str.9 = private unnamed_addr constant [16 x i8] c"int16_t %d %d :\00", align 1
@.str.10 = private unnamed_addr constant [17 x i8] c"uint16_t %u %u :\00", align 1
@.str.11 = private unnamed_addr constant [16 x i8] c"int32_t %d %d :\00", align 1
@.str.12 = private unnamed_addr constant [17 x i8] c"uint32_t %u %u :\00", align 1
@.str.13 = private unnamed_addr constant [18 x i8] c"int64_t %ld %ld :\00", align 1
@.str.14 = private unnamed_addr constant [13 x i8] c"%ld %ld %ld \00", align 1
@.str.15 = private unnamed_addr constant [9 x i8] c"%ld %ld \00", align 1
@.str.16 = private unnamed_addr constant [17 x i8] c"%ld %ld %ld %ld \00", align 1
@.str.17 = private unnamed_addr constant [19 x i8] c"uint64_t %lu %lu :\00", align 1
@.str.18 = private unnamed_addr constant [13 x i8] c"%lu %lu %lu \00", align 1
@.str.19 = private unnamed_addr constant [9 x i8] c"%lu %lu \00", align 1
@.str.20 = private unnamed_addr constant [17 x i8] c"%lu %lu %lu %lu \00", align 1
@.str.21 = private unnamed_addr constant [2 x i8] c"a\00", align 1
@.str.22 = private unnamed_addr constant [2 x i8] c"+\00", align 1
@.str.23 = private unnamed_addr constant [2 x i8] c"-\00", align 1
@.str.24 = private unnamed_addr constant [2 x i8] c"*\00", align 1
@.str.25 = private unnamed_addr constant [2 x i8] c"/\00", align 1
@.str.26 = private unnamed_addr constant [2 x i8] c"%\00", align 1
@.str.27 = private unnamed_addr constant [3 x i8] c"s/\00", align 1
@.str.28 = private unnamed_addr constant [3 x i8] c"s%\00", align 1
@.str.29 = private unnamed_addr constant [3 x i8] c"<<\00", align 1
@.str.30 = private unnamed_addr constant [3 x i8] c">>\00", align 1
@.str.31 = private unnamed_addr constant [4 x i8] c"s>>\00", align 1
@.str.32 = private unnamed_addr constant [2 x i8] c"c\00", align 1
@.str.33 = private unnamed_addr constant [3 x i8] c"sc\00", align 1
@.str.34 = private unnamed_addr constant [19 x i8] c"%d%d%d%d%d%d %d%d\0A\00", align 1
@.str.35 = private unnamed_addr constant [10 x i8] c"%g %g %g\0A\00", align 1
@.str.36 = private unnamed_addr constant [14 x i8] c"%u %d %lu %d\0A\00", align 1
@.str.37 = private unnamed_addr constant [16 x i8] c"%d %d %d %d %d\0A\00", align 1
@.str.38 = private unnamed_addr constant [11 x i8] c"%lx %x %x\0A\00", align 1
@.str.39 = private unnamed_addr constant [3 x i8] c"%d\00", align 1
@.str.40 = private unnamed_addr constant [4 x i8] c" %d\00", align 1
@.str.41 = private unnamed_addr constant [9 x i8] c" %ld %d\0A\00", align 1
@.str.42 = private unnamed_addr constant [4 x i8] c"%d \00", align 1
@.str.43 = private unnamed_addr constant [5 x i8] c"%ld \00", align 1
@.str.45 = private unnamed_addr constant [17 x i8] c"%s %016lx%016lx\0A\00", align 1
@seed = internal unnamed_addr global i64 88172645463325252, align 8

; Function Attrs: nofree noinline nounwind uwtable
define dso_local void @s8(i8 noundef signext %0, i8 noundef signext %1) local_unnamed_addr #0 {
  %3 = sext i8 %0 to i32
  %4 = sext i8 %1 to i32
  %5 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %3, i32 noundef %4)
  %6 = add i8 %1, %0
  %7 = sext i8 %6 to i32
  %8 = sub i8 %0, %1
  %9 = sext i8 %8 to i32
  %10 = mul i8 %1, %0
  %11 = sext i8 %10 to i32
  %12 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.1, i32 noundef %7, i32 noundef %9, i32 noundef %11)
  %13 = add i8 %1, -1
  %14 = icmp ult i8 %13, -2
  br i1 %14, label %15, label %25

15:                                               ; preds = %2
  %16 = sext i8 %0 to i16
  %17 = sext i8 %1 to i16
  %18 = sdiv i16 %16, %17
  %19 = zext i16 %18 to i32
  %20 = shl i32 %19, 24
  %21 = ashr exact i32 %20, 24
  %22 = srem i16 %16, %17
  %23 = sext i16 %22 to i32
  %24 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.2, i32 noundef %21, i32 noundef %23)
  br label %25

25:                                               ; preds = %15, %2
  %26 = and i8 %1, %0
  %27 = sext i8 %26 to i32
  %28 = or i8 %1, %0
  %29 = sext i8 %28 to i32
  %30 = xor i8 %1, %0
  %31 = sext i8 %30 to i32
  %32 = xor i8 %0, -1
  %33 = sext i8 %32 to i32
  %34 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.3, i32 noundef %27, i32 noundef %29, i32 noundef %31, i32 noundef %33)
  %35 = and i8 %1, 7
  %36 = shl i8 %0, %35
  %37 = sext i8 %36 to i32
  %38 = ashr i8 %0, %35
  %39 = sext i8 %38 to i32
  %40 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.2, i32 noundef %37, i32 noundef %39)
  %41 = sdiv i8 %0, 7
  %42 = sext i8 %41 to i32
  %43 = srem i8 %0, 10
  %44 = sext i8 %43 to i32
  %45 = mul i8 %0, 13
  %46 = sext i8 %45 to i32
  %47 = sdiv i8 %0, 8
  %48 = sext i8 %47 to i32
  %49 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.3, i32 noundef %42, i32 noundef %44, i32 noundef %46, i32 noundef %48)
  %50 = icmp slt i8 %0, %1
  %51 = zext i1 %50 to i32
  %52 = icmp sle i8 %0, %1
  %53 = zext i1 %52 to i32
  %54 = icmp sgt i8 %0, %1
  %55 = zext i1 %54 to i32
  %56 = icmp sge i8 %0, %1
  %57 = zext i1 %56 to i32
  %58 = icmp eq i8 %0, %1
  %59 = zext i1 %58 to i32
  %60 = icmp ne i8 %0, %1
  %61 = zext i1 %60 to i32
  %62 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.4, i32 noundef %51, i32 noundef %53, i32 noundef %55, i32 noundef %57, i32 noundef %59, i32 noundef %61)
  ret void
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr nocapture noundef readonly, ...) local_unnamed_addr #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture) #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture) #2

; Function Attrs: nofree noinline nounwind uwtable
define dso_local void @u8(i8 noundef zeroext %0, i8 noundef zeroext %1) local_unnamed_addr #0 {
  %3 = zext i8 %0 to i32
  %4 = zext i8 %1 to i32
  %5 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.5, i32 noundef %3, i32 noundef %4)
  %6 = add i8 %1, %0
  %7 = zext i8 %6 to i32
  %8 = sub i8 %0, %1
  %9 = zext i8 %8 to i32
  %10 = mul i8 %1, %0
  %11 = zext i8 %10 to i32
  %12 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.6, i32 noundef %7, i32 noundef %9, i32 noundef %11)
  %13 = add i8 %1, -1
  %14 = icmp ult i8 %13, -2
  br i1 %14, label %15, label %21

15:                                               ; preds = %2
  %16 = udiv i8 %0, %1
  %17 = zext i8 %16 to i32
  %18 = urem i8 %0, %1
  %19 = zext i8 %18 to i32
  %20 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.7, i32 noundef %17, i32 noundef %19)
  br label %21

21:                                               ; preds = %15, %2
  %22 = and i8 %1, %0
  %23 = zext i8 %22 to i32
  %24 = or i8 %1, %0
  %25 = zext i8 %24 to i32
  %26 = xor i8 %1, %0
  %27 = zext i8 %26 to i32
  %28 = xor i8 %0, -1
  %29 = zext i8 %28 to i32
  %30 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.8, i32 noundef %23, i32 noundef %25, i32 noundef %27, i32 noundef %29)
  %31 = and i8 %1, 7
  %32 = shl i8 %0, %31
  %33 = zext i8 %32 to i32
  %34 = lshr i8 %0, %31
  %35 = zext i8 %34 to i32
  %36 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.7, i32 noundef %33, i32 noundef %35)
  %37 = udiv i8 %0, 7
  %38 = zext nneg i8 %37 to i32
  %39 = urem i8 %0, 10
  %40 = zext nneg i8 %39 to i32
  %41 = mul i8 %0, 13
  %42 = zext i8 %41 to i32
  %43 = lshr i8 %0, 3
  %44 = zext nneg i8 %43 to i32
  %45 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.8, i32 noundef %38, i32 noundef %40, i32 noundef %42, i32 noundef %44)
  %46 = icmp ult i8 %0, %1
  %47 = zext i1 %46 to i32
  %48 = icmp ule i8 %0, %1
  %49 = zext i1 %48 to i32
  %50 = icmp ugt i8 %0, %1
  %51 = zext i1 %50 to i32
  %52 = icmp uge i8 %0, %1
  %53 = zext i1 %52 to i32
  %54 = icmp eq i8 %0, %1
  %55 = zext i1 %54 to i32
  %56 = icmp ne i8 %0, %1
  %57 = zext i1 %56 to i32
  %58 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.4, i32 noundef %47, i32 noundef %49, i32 noundef %51, i32 noundef %53, i32 noundef %55, i32 noundef %57)
  ret void
}

; Function Attrs: nofree noinline nounwind uwtable
define dso_local void @s16(i16 noundef signext %0, i16 noundef signext %1) local_unnamed_addr #0 {
  %3 = sext i16 %0 to i32
  %4 = sext i16 %1 to i32
  %5 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.9, i32 noundef %3, i32 noundef %4)
  %6 = add i16 %1, %0
  %7 = sext i16 %6 to i32
  %8 = sub i16 %0, %1
  %9 = sext i16 %8 to i32
  %10 = mul i16 %1, %0
  %11 = sext i16 %10 to i32
  %12 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.1, i32 noundef %7, i32 noundef %9, i32 noundef %11)
  %13 = add i16 %1, -1
  %14 = icmp ult i16 %13, -2
  br i1 %14, label %15, label %21

15:                                               ; preds = %2
  %16 = sdiv i32 %3, %4
  %17 = shl i32 %16, 16
  %18 = ashr exact i32 %17, 16
  %19 = srem i32 %3, %4
  %20 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.2, i32 noundef %18, i32 noundef %19)
  br label %21

21:                                               ; preds = %15, %2
  %22 = and i16 %1, %0
  %23 = sext i16 %22 to i32
  %24 = or i16 %1, %0
  %25 = sext i16 %24 to i32
  %26 = xor i16 %1, %0
  %27 = sext i16 %26 to i32
  %28 = xor i16 %0, -1
  %29 = sext i16 %28 to i32
  %30 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.3, i32 noundef %23, i32 noundef %25, i32 noundef %27, i32 noundef %29)
  %31 = and i16 %1, 15
  %32 = shl i16 %0, %31
  %33 = sext i16 %32 to i32
  %34 = ashr i16 %0, %31
  %35 = sext i16 %34 to i32
  %36 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.2, i32 noundef %33, i32 noundef %35)
  %37 = sdiv i16 %0, 7
  %38 = sext i16 %37 to i32
  %39 = srem i16 %0, 10
  %40 = sext i16 %39 to i32
  %41 = mul i16 %0, 13
  %42 = sext i16 %41 to i32
  %43 = sdiv i16 %0, 8
  %44 = sext i16 %43 to i32
  %45 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.3, i32 noundef %38, i32 noundef %40, i32 noundef %42, i32 noundef %44)
  %46 = icmp slt i16 %0, %1
  %47 = zext i1 %46 to i32
  %48 = icmp sle i16 %0, %1
  %49 = zext i1 %48 to i32
  %50 = icmp sgt i16 %0, %1
  %51 = zext i1 %50 to i32
  %52 = icmp sge i16 %0, %1
  %53 = zext i1 %52 to i32
  %54 = icmp eq i16 %0, %1
  %55 = zext i1 %54 to i32
  %56 = icmp ne i16 %0, %1
  %57 = zext i1 %56 to i32
  %58 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.4, i32 noundef %47, i32 noundef %49, i32 noundef %51, i32 noundef %53, i32 noundef %55, i32 noundef %57)
  ret void
}

; Function Attrs: nofree noinline nounwind uwtable
define dso_local void @u16(i16 noundef zeroext %0, i16 noundef zeroext %1) local_unnamed_addr #0 {
  %3 = zext i16 %0 to i32
  %4 = zext i16 %1 to i32
  %5 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.10, i32 noundef %3, i32 noundef %4)
  %6 = add i16 %1, %0
  %7 = zext i16 %6 to i32
  %8 = sub i16 %0, %1
  %9 = zext i16 %8 to i32
  %10 = mul i16 %1, %0
  %11 = zext i16 %10 to i32
  %12 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.6, i32 noundef %7, i32 noundef %9, i32 noundef %11)
  %13 = add i16 %1, -1
  %14 = icmp ult i16 %13, -2
  br i1 %14, label %15, label %21

15:                                               ; preds = %2
  %16 = udiv i16 %0, %1
  %17 = zext i16 %16 to i32
  %18 = urem i16 %0, %1
  %19 = zext i16 %18 to i32
  %20 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.7, i32 noundef %17, i32 noundef %19)
  br label %21

21:                                               ; preds = %15, %2
  %22 = and i16 %1, %0
  %23 = zext i16 %22 to i32
  %24 = or i16 %1, %0
  %25 = zext i16 %24 to i32
  %26 = xor i16 %1, %0
  %27 = zext i16 %26 to i32
  %28 = xor i16 %0, -1
  %29 = zext i16 %28 to i32
  %30 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.8, i32 noundef %23, i32 noundef %25, i32 noundef %27, i32 noundef %29)
  %31 = and i16 %1, 15
  %32 = shl i16 %0, %31
  %33 = zext i16 %32 to i32
  %34 = lshr i16 %0, %31
  %35 = zext i16 %34 to i32
  %36 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.7, i32 noundef %33, i32 noundef %35)
  %37 = udiv i16 %0, 7
  %38 = zext nneg i16 %37 to i32
  %39 = urem i16 %0, 10
  %40 = zext nneg i16 %39 to i32
  %41 = mul i16 %0, 13
  %42 = zext i16 %41 to i32
  %43 = lshr i16 %0, 3
  %44 = zext nneg i16 %43 to i32
  %45 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.8, i32 noundef %38, i32 noundef %40, i32 noundef %42, i32 noundef %44)
  %46 = icmp ult i16 %0, %1
  %47 = zext i1 %46 to i32
  %48 = icmp ule i16 %0, %1
  %49 = zext i1 %48 to i32
  %50 = icmp ugt i16 %0, %1
  %51 = zext i1 %50 to i32
  %52 = icmp uge i16 %0, %1
  %53 = zext i1 %52 to i32
  %54 = icmp eq i16 %0, %1
  %55 = zext i1 %54 to i32
  %56 = icmp ne i16 %0, %1
  %57 = zext i1 %56 to i32
  %58 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.4, i32 noundef %47, i32 noundef %49, i32 noundef %51, i32 noundef %53, i32 noundef %55, i32 noundef %57)
  ret void
}

; Function Attrs: nofree noinline nounwind uwtable
define dso_local void @s32(i32 noundef %0, i32 noundef %1) local_unnamed_addr #0 {
  %3 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.11, i32 noundef %0, i32 noundef %1)
  %4 = add nsw i32 %1, %0
  %5 = sub nsw i32 %0, %1
  %6 = mul nsw i32 %1, %0
  %7 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.1, i32 noundef %4, i32 noundef %5, i32 noundef %6)
  %8 = add i32 %1, -1
  %9 = icmp ult i32 %8, -2
  br i1 %9, label %10, label %14

10:                                               ; preds = %2
  %11 = sdiv i32 %0, %1
  %12 = srem i32 %0, %1
  %13 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.2, i32 noundef %11, i32 noundef %12)
  br label %14

14:                                               ; preds = %10, %2
  %15 = and i32 %1, %0
  %16 = or i32 %1, %0
  %17 = xor i32 %1, %0
  %18 = xor i32 %0, -1
  %19 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.3, i32 noundef %15, i32 noundef %16, i32 noundef %17, i32 noundef %18)
  %20 = and i32 %1, 31
  %21 = shl i32 %0, %20
  %22 = ashr i32 %0, %20
  %23 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.2, i32 noundef %21, i32 noundef %22)
  %24 = sdiv i32 %0, 7
  %25 = srem i32 %0, 10
  %26 = mul nsw i32 %0, 13
  %27 = sdiv i32 %0, 8
  %28 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.3, i32 noundef %24, i32 noundef %25, i32 noundef %26, i32 noundef %27)
  %29 = icmp slt i32 %0, %1
  %30 = zext i1 %29 to i32
  %31 = icmp sle i32 %0, %1
  %32 = zext i1 %31 to i32
  %33 = icmp sgt i32 %0, %1
  %34 = zext i1 %33 to i32
  %35 = icmp sge i32 %0, %1
  %36 = zext i1 %35 to i32
  %37 = icmp eq i32 %0, %1
  %38 = zext i1 %37 to i32
  %39 = icmp ne i32 %0, %1
  %40 = zext i1 %39 to i32
  %41 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.4, i32 noundef %30, i32 noundef %32, i32 noundef %34, i32 noundef %36, i32 noundef %38, i32 noundef %40)
  ret void
}

; Function Attrs: nofree noinline nounwind uwtable
define dso_local void @u32(i32 noundef %0, i32 noundef %1) local_unnamed_addr #0 {
  %3 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.12, i32 noundef %0, i32 noundef %1)
  %4 = add i32 %1, %0
  %5 = sub i32 %0, %1
  %6 = mul i32 %1, %0
  %7 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.6, i32 noundef %4, i32 noundef %5, i32 noundef %6)
  %8 = add i32 %1, -1
  %9 = icmp ult i32 %8, -2
  br i1 %9, label %10, label %14

10:                                               ; preds = %2
  %11 = udiv i32 %0, %1
  %12 = urem i32 %0, %1
  %13 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.7, i32 noundef %11, i32 noundef %12)
  br label %14

14:                                               ; preds = %10, %2
  %15 = and i32 %1, %0
  %16 = or i32 %1, %0
  %17 = xor i32 %1, %0
  %18 = xor i32 %0, -1
  %19 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.8, i32 noundef %15, i32 noundef %16, i32 noundef %17, i32 noundef %18)
  %20 = and i32 %1, 31
  %21 = shl i32 %0, %20
  %22 = lshr i32 %0, %20
  %23 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.7, i32 noundef %21, i32 noundef %22)
  %24 = udiv i32 %0, 7
  %25 = urem i32 %0, 10
  %26 = mul i32 %0, 13
  %27 = lshr i32 %0, 3
  %28 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.8, i32 noundef %24, i32 noundef %25, i32 noundef %26, i32 noundef %27)
  %29 = icmp ult i32 %0, %1
  %30 = zext i1 %29 to i32
  %31 = icmp ule i32 %0, %1
  %32 = zext i1 %31 to i32
  %33 = icmp ugt i32 %0, %1
  %34 = zext i1 %33 to i32
  %35 = icmp uge i32 %0, %1
  %36 = zext i1 %35 to i32
  %37 = icmp eq i32 %0, %1
  %38 = zext i1 %37 to i32
  %39 = icmp ne i32 %0, %1
  %40 = zext i1 %39 to i32
  %41 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.4, i32 noundef %30, i32 noundef %32, i32 noundef %34, i32 noundef %36, i32 noundef %38, i32 noundef %40)
  ret void
}

; Function Attrs: nofree noinline nounwind uwtable
define dso_local void @s64(i64 noundef %0, i64 noundef %1) local_unnamed_addr #0 {
  %3 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.13, i64 noundef %0, i64 noundef %1)
  %4 = add nsw i64 %1, %0
  %5 = sub nsw i64 %0, %1
  %6 = mul nsw i64 %1, %0
  %7 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.14, i64 noundef %4, i64 noundef %5, i64 noundef %6)
  %8 = add i64 %1, -1
  %9 = icmp ult i64 %8, -2
  br i1 %9, label %10, label %14

10:                                               ; preds = %2
  %11 = sdiv i64 %0, %1
  %12 = srem i64 %0, %1
  %13 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.15, i64 noundef %11, i64 noundef %12)
  br label %14

14:                                               ; preds = %10, %2
  %15 = and i64 %1, %0
  %16 = or i64 %1, %0
  %17 = xor i64 %1, %0
  %18 = xor i64 %0, -1
  %19 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.16, i64 noundef %15, i64 noundef %16, i64 noundef %17, i64 noundef %18)
  %20 = and i64 %1, 63
  %21 = shl i64 %0, %20
  %22 = ashr i64 %0, %20
  %23 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.15, i64 noundef %21, i64 noundef %22)
  %24 = sdiv i64 %0, 7
  %25 = srem i64 %0, 10
  %26 = mul nsw i64 %0, 13
  %27 = sdiv i64 %0, 8
  %28 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.16, i64 noundef %24, i64 noundef %25, i64 noundef %26, i64 noundef %27)
  %29 = icmp slt i64 %0, %1
  %30 = zext i1 %29 to i32
  %31 = icmp sle i64 %0, %1
  %32 = zext i1 %31 to i32
  %33 = icmp sgt i64 %0, %1
  %34 = zext i1 %33 to i32
  %35 = icmp sge i64 %0, %1
  %36 = zext i1 %35 to i32
  %37 = icmp eq i64 %0, %1
  %38 = zext i1 %37 to i32
  %39 = icmp ne i64 %0, %1
  %40 = zext i1 %39 to i32
  %41 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.4, i32 noundef %30, i32 noundef %32, i32 noundef %34, i32 noundef %36, i32 noundef %38, i32 noundef %40)
  ret void
}

; Function Attrs: nofree noinline nounwind uwtable
define dso_local void @u64(i64 noundef %0, i64 noundef %1) local_unnamed_addr #0 {
  %3 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.17, i64 noundef %0, i64 noundef %1)
  %4 = add i64 %1, %0
  %5 = sub i64 %0, %1
  %6 = mul i64 %1, %0
  %7 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.18, i64 noundef %4, i64 noundef %5, i64 noundef %6)
  %8 = add i64 %1, -1
  %9 = icmp ult i64 %8, -2
  br i1 %9, label %10, label %14

10:                                               ; preds = %2
  %11 = udiv i64 %0, %1
  %12 = urem i64 %0, %1
  %13 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.19, i64 noundef %11, i64 noundef %12)
  br label %14

14:                                               ; preds = %10, %2
  %15 = and i64 %1, %0
  %16 = or i64 %1, %0
  %17 = xor i64 %1, %0
  %18 = xor i64 %0, -1
  %19 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.20, i64 noundef %15, i64 noundef %16, i64 noundef %17, i64 noundef %18)
  %20 = and i64 %1, 63
  %21 = shl i64 %0, %20
  %22 = lshr i64 %0, %20
  %23 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.19, i64 noundef %21, i64 noundef %22)
  %24 = udiv i64 %0, 7
  %25 = urem i64 %0, 10
  %26 = mul i64 %0, 13
  %27 = lshr i64 %0, 3
  %28 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.20, i64 noundef %24, i64 noundef %25, i64 noundef %26, i64 noundef %27)
  %29 = icmp ult i64 %0, %1
  %30 = zext i1 %29 to i32
  %31 = icmp ule i64 %0, %1
  %32 = zext i1 %31 to i32
  %33 = icmp ugt i64 %0, %1
  %34 = zext i1 %33 to i32
  %35 = icmp uge i64 %0, %1
  %36 = zext i1 %35 to i32
  %37 = icmp eq i64 %0, %1
  %38 = zext i1 %37 to i32
  %39 = icmp ne i64 %0, %1
  %40 = zext i1 %39 to i32
  %41 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.4, i32 noundef %30, i32 noundef %32, i32 noundef %34, i32 noundef %36, i32 noundef %38, i32 noundef %40)
  ret void
}

; Function Attrs: nofree noinline nounwind uwtable
define dso_local void @w(i64 noundef %0, i64 noundef %1, i64 noundef %2, i64 noundef %3) local_unnamed_addr #0 {
  %5 = zext i64 %1 to i128
  %6 = shl nuw i128 %5, 64
  %7 = zext i64 %0 to i128
  %8 = or disjoint i128 %6, %7
  %9 = zext i64 %3 to i128
  %10 = shl nuw i128 %9, 64
  %11 = zext i64 %2 to i128
  %12 = or disjoint i128 %10, %11
  %13 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.45, ptr noundef nonnull @.str.21, i64 noundef %1, i64 noundef %0)
  %14 = add i128 %12, %8
  %15 = trunc i128 %14 to i64
  %16 = lshr i128 %14, 64
  %17 = trunc i128 %16 to i64
  %18 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.45, ptr noundef nonnull @.str.22, i64 noundef %17, i64 noundef %15)
  %19 = sub i128 %8, %12
  %20 = trunc i128 %19 to i64
  %21 = lshr i128 %19, 64
  %22 = trunc i128 %21 to i64
  %23 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.45, ptr noundef nonnull @.str.23, i64 noundef %22, i64 noundef %20)
  %24 = mul i128 %12, %8
  %25 = trunc i128 %24 to i64
  %26 = lshr i128 %24, 64
  %27 = trunc i128 %26 to i64
  %28 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.45, ptr noundef nonnull @.str.24, i64 noundef %27, i64 noundef %25)
  %29 = icmp eq i128 %12, 0
  br i1 %29, label %57, label %30

30:                                               ; preds = %4
  %31 = freeze i128 %8
  %32 = freeze i128 %12
  %33 = udiv i128 %31, %32
  %34 = trunc i128 %33 to i64
  %35 = lshr i128 %33, 64
  %36 = trunc i128 %35 to i64
  %37 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.45, ptr noundef nonnull @.str.25, i64 noundef %36, i64 noundef %34)
  %38 = mul i128 %33, %32
  %39 = sub i128 %31, %38
  %40 = trunc i128 %39 to i64
  %41 = lshr i128 %39, 64
  %42 = trunc i128 %41 to i64
  %43 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.45, ptr noundef nonnull @.str.26, i64 noundef %42, i64 noundef %40)
  %44 = freeze i128 %8
  %45 = freeze i128 %12
  %46 = sdiv i128 %44, %45
  %47 = trunc i128 %46 to i64
  %48 = lshr i128 %46, 64
  %49 = trunc i128 %48 to i64
  %50 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.45, ptr noundef nonnull @.str.27, i64 noundef %49, i64 noundef %47)
  %51 = mul i128 %46, %45
  %52 = sub i128 %44, %51
  %53 = trunc i128 %52 to i64
  %54 = lshr i128 %52, 64
  %55 = trunc i128 %54 to i64
  %56 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.45, ptr noundef nonnull @.str.28, i64 noundef %55, i64 noundef %53)
  br label %57

57:                                               ; preds = %30, %4
  %58 = trunc i64 %2 to i32
  %59 = and i32 %58, 127
  %60 = zext nneg i32 %59 to i128
  %61 = shl i128 %8, %60
  %62 = trunc i128 %61 to i64
  %63 = lshr i128 %61, 64
  %64 = trunc i128 %63 to i64
  %65 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.45, ptr noundef nonnull @.str.29, i64 noundef %64, i64 noundef %62)
  %66 = lshr i128 %8, %60
  %67 = trunc i128 %66 to i64
  %68 = lshr i128 %66, 64
  %69 = trunc i128 %68 to i64
  %70 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.45, ptr noundef nonnull @.str.30, i64 noundef %69, i64 noundef %67)
  %71 = ashr i128 %8, %60
  %72 = trunc i128 %71 to i64
  %73 = lshr i128 %71, 64
  %74 = trunc i128 %73 to i64
  %75 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.45, ptr noundef nonnull @.str.31, i64 noundef %74, i64 noundef %72)
  %76 = shl i128 %7, 65
  %77 = lshr i128 %8, 3
  %78 = or i128 %77, %76
  %79 = trunc i128 %77 to i64
  %80 = lshr i128 %78, 64
  %81 = trunc i128 %80 to i64
  %82 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.45, ptr noundef nonnull @.str.32, i64 noundef %81, i64 noundef %79)
  %83 = ashr i128 %6, 70
  %84 = trunc i128 %83 to i64
  %85 = lshr i128 %83, 64
  %86 = trunc i128 %85 to i64
  %87 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.45, ptr noundef nonnull @.str.33, i64 noundef %86, i64 noundef %84)
  %88 = icmp ult i128 %8, %12
  %89 = zext i1 %88 to i32
  %90 = icmp ule i128 %8, %12
  %91 = zext i1 %90 to i32
  %92 = icmp ugt i128 %8, %12
  %93 = zext i1 %92 to i32
  %94 = icmp uge i128 %8, %12
  %95 = zext i1 %94 to i32
  %96 = icmp eq i128 %8, %12
  %97 = zext i1 %96 to i32
  %98 = icmp ne i128 %8, %12
  %99 = zext i1 %98 to i32
  %100 = icmp slt i128 %8, %12
  %101 = zext i1 %100 to i32
  %102 = icmp sge i128 %8, %12
  %103 = zext i1 %102 to i32
  %104 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.34, i32 noundef %89, i32 noundef %91, i32 noundef %93, i32 noundef %95, i32 noundef %97, i32 noundef %99, i32 noundef %101, i32 noundef %103)
  %105 = uitofp i128 %8 to double
  %106 = sitofp i128 %8 to double
  %107 = sitofp i128 %12 to float
  %108 = fpext float %107 to double
  %109 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.35, double noundef %105, double noundef %106, double noundef %108)
  ret void
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local noundef i32 @sw(i32 noundef %0) local_unnamed_addr #3 {
  switch i32 %0, label %10 [
    i32 0, label %11
    i32 1, label %2
    i32 2, label %3
    i32 3, label %4
    i32 5, label %5
    i32 6, label %6
    i32 900, label %7
    i32 -7, label %8
    i32 1000000, label %9
  ]

2:                                                ; preds = %1
  br label %11

3:                                                ; preds = %1
  br label %11

4:                                                ; preds = %1
  br label %11

5:                                                ; preds = %1
  br label %11

6:                                                ; preds = %1
  br label %11

7:                                                ; preds = %1
  br label %11

8:                                                ; preds = %1
  br label %11

9:                                                ; preds = %1
  br label %11

10:                                               ; preds = %1
  br label %11

11:                                               ; preds = %1, %10, %9, %8, %7, %6, %5, %4, %3, %2
  %12 = phi i32 [ -1, %10 ], [ 3, %9 ], [ 77, %8 ], [ 9, %7 ], [ 2, %6 ], [ 11, %5 ], [ 9, %4 ], [ 1, %3 ], [ 7, %2 ], [ 5, %1 ]
  ret i32 %12
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local noundef i64 @sparse(i64 noundef %0) local_unnamed_addr #3 {
  switch i64 %0, label %5 [
    i64 1, label %6
    i64 100000, label %2
    i64 -5000000000, label %3
    i64 70000000000, label %4
  ]

2:                                                ; preds = %1
  br label %6

3:                                                ; preds = %1
  br label %6

4:                                                ; preds = %1
  br label %6

5:                                                ; preds = %1
  br label %6

6:                                                ; preds = %1, %5, %4, %3, %2
  %7 = phi i64 [ 0, %5 ], [ 2, %4 ], [ 1, %3 ], [ 7, %2 ], [ 5, %1 ]
  ret i64 %7
}

; Function Attrs: nofree noinline nounwind uwtable
define dso_local void @bits(ptr nocapture noundef %0, i32 noundef %1) local_unnamed_addr #0 {
  %3 = load i64, ptr %0, align 8
  %4 = trunc i64 %3 to i32
  %5 = add i32 %4, %1
  %6 = and i32 %5, 7
  %7 = shl i32 %1, 3
  %8 = sub i32 %4, %7
  %9 = and i32 %8, 248
  %10 = or disjoint i32 %6, %9
  %11 = zext nneg i32 %10 to i64
  %12 = lshr i64 %3, 8
  %13 = mul nuw nsw i64 %12, 3
  %14 = sext i32 %1 to i64
  %15 = add nsw i64 %13, %14
  %16 = shl i64 %15, 8
  %17 = and i64 %16, 2199023255296
  %18 = and i64 %3, -2199023255552
  %19 = or disjoint i64 %17, %18
  %20 = or disjoint i64 %19, %11
  %21 = xor i64 %20, 2199023255552
  store i64 %21, ptr %0, align 8
  %22 = shl nuw i64 %11, 56
  %23 = ashr i64 %22, 59
  %24 = trunc i64 %23 to i32
  %25 = and i64 %15, 8589934591
  %26 = shl i64 %21, 22
  %27 = ashr i64 %26, 63
  %28 = trunc i64 %27 to i32
  %29 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.36, i32 noundef %6, i32 noundef %24, i64 noundef %25, i32 noundef %28)
  ret void
}

; Function Attrs: nofree nounwind uwtable
define dso_local noundef i32 @main() local_unnamed_addr #4 {
  %1 = alloca %struct.bf, align 8
  br label %2

2:                                                ; preds = %0, %41
  %3 = phi i32 [ 0, %0 ], [ %84, %41 ]
  %4 = load i64, ptr @seed, align 8, !tbaa !5
  %5 = shl i64 %4, 13
  %6 = xor i64 %5, %4
  %7 = lshr i64 %6, 7
  %8 = xor i64 %7, %6
  %9 = shl i64 %8, 17
  %10 = xor i64 %9, %8
  %11 = shl i64 %10, 13
  %12 = xor i64 %11, %10
  %13 = lshr i64 %12, 7
  %14 = xor i64 %13, %12
  %15 = shl i64 %14, 17
  %16 = xor i64 %15, %14
  store i64 %16, ptr @seed, align 8, !tbaa !5
  %17 = trunc i32 %3 to i8
  %18 = urem i8 %17, 5
  %19 = icmp eq i8 %18, 0
  %20 = select i1 %19, i64 %10, i64 %16
  %21 = urem i8 %17, 7
  %22 = icmp eq i8 %21, 0
  %23 = lshr i64 %20, 60
  %24 = select i1 %22, i64 %23, i64 %20
  %25 = trunc i64 %8 to i8
  %26 = trunc i64 %24 to i8
  tail call void @s8(i8 noundef signext %25, i8 noundef signext %26)
  tail call void @u8(i8 noundef zeroext %25, i8 noundef zeroext %26)
  %27 = trunc i64 %8 to i16
  %28 = trunc i64 %24 to i16
  tail call void @s16(i16 noundef signext %27, i16 noundef signext %28)
  tail call void @u16(i16 noundef zeroext %27, i16 noundef zeroext %28)
  %29 = trunc i64 %10 to i32
  %30 = trunc i64 %24 to i32
  tail call void @s32(i32 noundef %29, i32 noundef %30)
  tail call void @u32(i32 noundef %29, i32 noundef %30)
  tail call void @s64(i64 noundef %10, i64 noundef %24)
  tail call void @u64(i64 noundef %10, i64 noundef %24)
  %31 = urem i8 %17, 3
  %32 = icmp eq i8 %31, 0
  br i1 %32, label %33, label %41

33:                                               ; preds = %2
  %34 = load i64, ptr @seed, align 8, !tbaa !5
  %35 = shl i64 %34, 13
  %36 = xor i64 %35, %34
  %37 = lshr i64 %36, 7
  %38 = xor i64 %37, %36
  %39 = shl i64 %38, 17
  %40 = xor i64 %39, %38
  store i64 %40, ptr @seed, align 8, !tbaa !5
  br label %41

41:                                               ; preds = %2, %33
  %42 = phi i64 [ %40, %33 ], [ 0, %2 ]
  %43 = and i32 %3, 31
  %44 = zext nneg i32 %43 to i64
  %45 = lshr i64 %24, %44
  tail call void @w(i64 noundef %24, i64 noundef %10, i64 noundef %45, i64 noundef %42)
  %46 = tail call i64 @llvm.ctpop.i64(i64 %10), !range !9
  %47 = trunc i64 %46 to i32
  %48 = or i64 %10, 1
  %49 = tail call i64 @llvm.ctlz.i64(i64 %48, i1 true), !range !10
  %50 = trunc i64 %49 to i32
  %51 = or i64 %10, -9223372036854775808
  %52 = tail call i64 @llvm.cttz.i64(i64 %51, i1 true), !range !10
  %53 = trunc i64 %52 to i32
  %54 = or i32 %30, 1
  %55 = tail call i32 @llvm.ctlz.i32(i32 %54, i1 true), !range !11
  %56 = or i32 %30, -2147483648
  %57 = tail call i32 @llvm.cttz.i32(i32 %56, i1 true), !range !11
  %58 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.37, i32 noundef %47, i32 noundef %50, i32 noundef %53, i32 noundef %55, i32 noundef %57)
  %59 = tail call i64 @llvm.bswap.i64(i64 %10)
  %60 = tail call i32 @llvm.bswap.i32(i32 %29)
  %61 = tail call i16 @llvm.bswap.i16(i16 %27)
  %62 = zext i16 %61 to i32
  %63 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.38, i64 noundef %59, i32 noundef %60, i32 noundef %62)
  %64 = tail call { i32, i1 } @llvm.sadd.with.overflow.i32(i32 %29, i32 %30)
  %65 = extractvalue { i32, i1 } %64, 1
  %66 = extractvalue { i32, i1 } %64, 0
  %67 = zext i1 %65 to i32
  %68 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.39, i32 noundef %67)
  %69 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.40, i32 noundef %66)
  %70 = tail call { i32, i1 } @llvm.smul.with.overflow.i32(i32 %29, i32 %30)
  %71 = extractvalue { i32, i1 } %70, 1
  %72 = zext i1 %71 to i32
  %73 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.40, i32 noundef %72)
  %74 = ashr i64 %10, %44
  %75 = ashr i64 %24, 33
  %76 = tail call { i64, i1 } @llvm.smul.with.overflow.i64(i64 %74, i64 %75)
  %77 = extractvalue { i64, i1 } %76, 1
  %78 = extractvalue { i64, i1 } %76, 0
  %79 = zext i1 %77 to i32
  %80 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.40, i32 noundef %79)
  %81 = icmp ult i32 %29, %30
  %82 = zext i1 %81 to i32
  %83 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.41, i64 noundef %78, i32 noundef %82)
  %84 = add nuw nsw i32 %3, 1
  %85 = icmp eq i32 %84, 40
  br i1 %85, label %86, label %2, !llvm.loop !12

86:                                               ; preds = %41
  %87 = tail call i32 @sw(i32 noundef 0), !range !14
  %88 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.42, i32 noundef %87)
  %89 = tail call i32 @sw(i32 noundef 1), !range !14
  %90 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.42, i32 noundef %89)
  %91 = tail call i32 @sw(i32 noundef 2), !range !14
  %92 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.42, i32 noundef %91)
  %93 = tail call i32 @sw(i32 noundef 3), !range !14
  %94 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.42, i32 noundef %93)
  %95 = tail call i32 @sw(i32 noundef 4), !range !14
  %96 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.42, i32 noundef %95)
  %97 = tail call i32 @sw(i32 noundef 5), !range !14
  %98 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.42, i32 noundef %97)
  %99 = tail call i32 @sw(i32 noundef 6), !range !14
  %100 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.42, i32 noundef %99)
  %101 = tail call i32 @sw(i32 noundef 7), !range !14
  %102 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.42, i32 noundef %101)
  %103 = tail call i32 @sw(i32 noundef 900), !range !14
  %104 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.42, i32 noundef %103)
  %105 = tail call i32 @sw(i32 noundef -7), !range !14
  %106 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.42, i32 noundef %105)
  %107 = tail call i32 @sw(i32 noundef 1000000), !range !14
  %108 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.42, i32 noundef %107)
  %109 = tail call i32 @sw(i32 noundef -1), !range !14
  %110 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.42, i32 noundef %109)
  %111 = tail call i64 @sparse(i64 noundef 1), !range !15
  %112 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.43, i64 noundef %111)
  %113 = tail call i64 @sparse(i64 noundef 100000), !range !15
  %114 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.43, i64 noundef %113)
  %115 = tail call i64 @sparse(i64 noundef -5000000000), !range !15
  %116 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.43, i64 noundef %115)
  %117 = tail call i64 @sparse(i64 noundef 70000000000), !range !15
  %118 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.43, i64 noundef %117)
  %119 = tail call i64 @sparse(i64 noundef 3), !range !15
  %120 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.43, i64 noundef %119)
  %121 = tail call i32 @putchar(i32 10)
  call void @llvm.lifetime.start.p0(i64 8, ptr nonnull %1) #7
  store i64 785, ptr %1, align 8
  call void @bits(ptr noundef nonnull %1, i32 noundef 0)
  call void @bits(ptr noundef nonnull %1, i32 noundef 1)
  call void @bits(ptr noundef nonnull %1, i32 noundef 2)
  call void @bits(ptr noundef nonnull %1, i32 noundef 3)
  call void @bits(ptr noundef nonnull %1, i32 noundef 4)
  call void @bits(ptr noundef nonnull %1, i32 noundef 5)
  call void @bits(ptr noundef nonnull %1, i32 noundef 6)
  call void @bits(ptr noundef nonnull %1, i32 noundef 7)
  call void @bits(ptr noundef nonnull %1, i32 noundef 8)
  call void @bits(ptr noundef nonnull %1, i32 noundef 9)
  call void @llvm.lifetime.end.p0(i64 8, ptr nonnull %1) #7
  ret i32 0
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i64 @llvm.ctpop.i64(i64) #5

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i64 @llvm.ctlz.i64(i64, i1 immarg) #5

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i64 @llvm.cttz.i64(i64, i1 immarg) #5

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.ctlz.i32(i32, i1 immarg) #5

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.cttz.i32(i32, i1 immarg) #5

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i64 @llvm.bswap.i64(i64) #5

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.bswap.i32(i32) #5

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i16 @llvm.bswap.i16(i16) #5

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare { i32, i1 } @llvm.sadd.with.overflow.i32(i32, i32) #5

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare { i32, i1 } @llvm.smul.with.overflow.i32(i32, i32) #5

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare { i64, i1 } @llvm.smul.with.overflow.i64(i64, i64) #5

; Function Attrs: nofree nounwind
declare noundef i32 @putchar(i32 noundef) local_unnamed_addr #6

attributes #0 = { nofree noinline nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #3 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nofree nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) }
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
!6 = !{!"long", !7, i64 0}
!7 = !{!"omnipotent char", !8, i64 0}
!8 = !{!"Simple C/C++ TBAA"}
!9 = !{i64 0, i64 65}
!10 = !{i64 0, i64 64}
!11 = !{i32 0, i32 32}
!12 = distinct !{!12, !13}
!13 = !{!"llvm.loop.mustprogress"}
!14 = !{i32 -1, i32 78}
!15 = !{i64 0, i64 8}
