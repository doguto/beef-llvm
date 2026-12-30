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
@__const.main.xs = private unnamed_addr constant [12 x i32] [i32 0, i32 1, i32 2, i32 3, i32 4, i32 5, i32 6, i32 7, i32 900, i32 -7, i32 1000000, i32 -1], align 16
@.str.42 = private unnamed_addr constant [4 x i8] c"%d \00", align 1
@.str.43 = private unnamed_addr constant [5 x i8] c"%ld \00", align 1
@.str.44 = private unnamed_addr constant [1 x i8] zeroinitializer, align 1
@__const.main.f = private unnamed_addr constant { i8, i8, i8, i8, i8, i8, [2 x i8] } { i8 17, i8 3, i8 0, i8 0, i8 0, i8 0, [2 x i8] undef }, align 8
@.str.45 = private unnamed_addr constant [17 x i8] c"%s %016lx%016lx\0A\00", align 1
@seed = internal global i64 88172645463325252, align 8

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @s8(i8 noundef signext %0, i8 noundef signext %1) #0 {
  %3 = alloca i8, align 1
  %4 = alloca i8, align 1
  %5 = alloca i32, align 4
  store i8 %0, ptr %3, align 1
  store i8 %1, ptr %4, align 1
  %6 = load i8, ptr %3, align 1
  %7 = sext i8 %6 to i32
  %8 = load i8, ptr %4, align 1
  %9 = sext i8 %8 to i32
  %10 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %7, i32 noundef %9)
  %11 = load i8, ptr %3, align 1
  %12 = sext i8 %11 to i32
  %13 = load i8, ptr %4, align 1
  %14 = sext i8 %13 to i32
  %15 = add nsw i32 %12, %14
  %16 = trunc i32 %15 to i8
  %17 = sext i8 %16 to i32
  %18 = load i8, ptr %3, align 1
  %19 = sext i8 %18 to i32
  %20 = load i8, ptr %4, align 1
  %21 = sext i8 %20 to i32
  %22 = sub nsw i32 %19, %21
  %23 = trunc i32 %22 to i8
  %24 = sext i8 %23 to i32
  %25 = load i8, ptr %3, align 1
  %26 = sext i8 %25 to i32
  %27 = load i8, ptr %4, align 1
  %28 = sext i8 %27 to i32
  %29 = mul nsw i32 %26, %28
  %30 = trunc i32 %29 to i8
  %31 = sext i8 %30 to i32
  %32 = call i32 (ptr, ...) @printf(ptr noundef @.str.1, i32 noundef %17, i32 noundef %24, i32 noundef %31)
  %33 = load i8, ptr %4, align 1
  %34 = sext i8 %33 to i32
  %35 = icmp ne i32 %34, 0
  br i1 %35, label %36, label %56

36:                                               ; preds = %2
  %37 = load i8, ptr %4, align 1
  %38 = sext i8 %37 to i32
  %39 = icmp ne i32 %38, -1
  br i1 %39, label %40, label %56

40:                                               ; preds = %36
  %41 = load i8, ptr %3, align 1
  %42 = sext i8 %41 to i32
  %43 = load i8, ptr %4, align 1
  %44 = sext i8 %43 to i32
  %45 = sdiv i32 %42, %44
  %46 = trunc i32 %45 to i8
  %47 = sext i8 %46 to i32
  %48 = load i8, ptr %3, align 1
  %49 = sext i8 %48 to i32
  %50 = load i8, ptr %4, align 1
  %51 = sext i8 %50 to i32
  %52 = srem i32 %49, %51
  %53 = trunc i32 %52 to i8
  %54 = sext i8 %53 to i32
  %55 = call i32 (ptr, ...) @printf(ptr noundef @.str.2, i32 noundef %47, i32 noundef %54)
  br label %56

56:                                               ; preds = %40, %36, %2
  %57 = load i8, ptr %3, align 1
  %58 = sext i8 %57 to i32
  %59 = load i8, ptr %4, align 1
  %60 = sext i8 %59 to i32
  %61 = and i32 %58, %60
  %62 = trunc i32 %61 to i8
  %63 = sext i8 %62 to i32
  %64 = load i8, ptr %3, align 1
  %65 = sext i8 %64 to i32
  %66 = load i8, ptr %4, align 1
  %67 = sext i8 %66 to i32
  %68 = or i32 %65, %67
  %69 = trunc i32 %68 to i8
  %70 = sext i8 %69 to i32
  %71 = load i8, ptr %3, align 1
  %72 = sext i8 %71 to i32
  %73 = load i8, ptr %4, align 1
  %74 = sext i8 %73 to i32
  %75 = xor i32 %72, %74
  %76 = trunc i32 %75 to i8
  %77 = sext i8 %76 to i32
  %78 = load i8, ptr %3, align 1
  %79 = sext i8 %78 to i32
  %80 = xor i32 %79, -1
  %81 = trunc i32 %80 to i8
  %82 = sext i8 %81 to i32
  %83 = call i32 (ptr, ...) @printf(ptr noundef @.str.3, i32 noundef %63, i32 noundef %70, i32 noundef %77, i32 noundef %82)
  %84 = load i8, ptr %4, align 1
  %85 = sext i8 %84 to i64
  %86 = and i64 %85, 7
  %87 = trunc i64 %86 to i32
  store i32 %87, ptr %5, align 4
  %88 = load i8, ptr %3, align 1
  %89 = sext i8 %88 to i32
  %90 = load i32, ptr %5, align 4
  %91 = shl i32 %89, %90
  %92 = trunc i32 %91 to i8
  %93 = sext i8 %92 to i32
  %94 = load i8, ptr %3, align 1
  %95 = sext i8 %94 to i32
  %96 = load i32, ptr %5, align 4
  %97 = ashr i32 %95, %96
  %98 = trunc i32 %97 to i8
  %99 = sext i8 %98 to i32
  %100 = call i32 (ptr, ...) @printf(ptr noundef @.str.2, i32 noundef %93, i32 noundef %99)
  %101 = load i8, ptr %3, align 1
  %102 = sext i8 %101 to i32
  %103 = sdiv i32 %102, 7
  %104 = trunc i32 %103 to i8
  %105 = sext i8 %104 to i32
  %106 = load i8, ptr %3, align 1
  %107 = sext i8 %106 to i32
  %108 = srem i32 %107, 10
  %109 = trunc i32 %108 to i8
  %110 = sext i8 %109 to i32
  %111 = load i8, ptr %3, align 1
  %112 = sext i8 %111 to i32
  %113 = mul nsw i32 %112, 13
  %114 = trunc i32 %113 to i8
  %115 = sext i8 %114 to i32
  %116 = load i8, ptr %3, align 1
  %117 = sext i8 %116 to i32
  %118 = sdiv i32 %117, 8
  %119 = trunc i32 %118 to i8
  %120 = sext i8 %119 to i32
  %121 = call i32 (ptr, ...) @printf(ptr noundef @.str.3, i32 noundef %105, i32 noundef %110, i32 noundef %115, i32 noundef %120)
  %122 = load i8, ptr %3, align 1
  %123 = sext i8 %122 to i32
  %124 = load i8, ptr %4, align 1
  %125 = sext i8 %124 to i32
  %126 = icmp slt i32 %123, %125
  %127 = zext i1 %126 to i32
  %128 = load i8, ptr %3, align 1
  %129 = sext i8 %128 to i32
  %130 = load i8, ptr %4, align 1
  %131 = sext i8 %130 to i32
  %132 = icmp sle i32 %129, %131
  %133 = zext i1 %132 to i32
  %134 = load i8, ptr %3, align 1
  %135 = sext i8 %134 to i32
  %136 = load i8, ptr %4, align 1
  %137 = sext i8 %136 to i32
  %138 = icmp sgt i32 %135, %137
  %139 = zext i1 %138 to i32
  %140 = load i8, ptr %3, align 1
  %141 = sext i8 %140 to i32
  %142 = load i8, ptr %4, align 1
  %143 = sext i8 %142 to i32
  %144 = icmp sge i32 %141, %143
  %145 = zext i1 %144 to i32
  %146 = load i8, ptr %3, align 1
  %147 = sext i8 %146 to i32
  %148 = load i8, ptr %4, align 1
  %149 = sext i8 %148 to i32
  %150 = icmp eq i32 %147, %149
  %151 = zext i1 %150 to i32
  %152 = load i8, ptr %3, align 1
  %153 = sext i8 %152 to i32
  %154 = load i8, ptr %4, align 1
  %155 = sext i8 %154 to i32
  %156 = icmp ne i32 %153, %155
  %157 = zext i1 %156 to i32
  %158 = call i32 (ptr, ...) @printf(ptr noundef @.str.4, i32 noundef %127, i32 noundef %133, i32 noundef %139, i32 noundef %145, i32 noundef %151, i32 noundef %157)
  ret void
}

declare i32 @printf(ptr noundef, ...) #1

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @u8(i8 noundef zeroext %0, i8 noundef zeroext %1) #0 {
  %3 = alloca i8, align 1
  %4 = alloca i8, align 1
  %5 = alloca i32, align 4
  store i8 %0, ptr %3, align 1
  store i8 %1, ptr %4, align 1
  %6 = load i8, ptr %3, align 1
  %7 = zext i8 %6 to i32
  %8 = load i8, ptr %4, align 1
  %9 = zext i8 %8 to i32
  %10 = call i32 (ptr, ...) @printf(ptr noundef @.str.5, i32 noundef %7, i32 noundef %9)
  %11 = load i8, ptr %3, align 1
  %12 = zext i8 %11 to i32
  %13 = load i8, ptr %4, align 1
  %14 = zext i8 %13 to i32
  %15 = add nsw i32 %12, %14
  %16 = trunc i32 %15 to i8
  %17 = zext i8 %16 to i32
  %18 = load i8, ptr %3, align 1
  %19 = zext i8 %18 to i32
  %20 = load i8, ptr %4, align 1
  %21 = zext i8 %20 to i32
  %22 = sub nsw i32 %19, %21
  %23 = trunc i32 %22 to i8
  %24 = zext i8 %23 to i32
  %25 = load i8, ptr %3, align 1
  %26 = zext i8 %25 to i32
  %27 = load i8, ptr %4, align 1
  %28 = zext i8 %27 to i32
  %29 = mul nsw i32 %26, %28
  %30 = trunc i32 %29 to i8
  %31 = zext i8 %30 to i32
  %32 = call i32 (ptr, ...) @printf(ptr noundef @.str.6, i32 noundef %17, i32 noundef %24, i32 noundef %31)
  %33 = load i8, ptr %4, align 1
  %34 = zext i8 %33 to i32
  %35 = icmp ne i32 %34, 0
  br i1 %35, label %36, label %56

36:                                               ; preds = %2
  %37 = load i8, ptr %4, align 1
  %38 = zext i8 %37 to i32
  %39 = icmp ne i32 %38, 255
  br i1 %39, label %40, label %56

40:                                               ; preds = %36
  %41 = load i8, ptr %3, align 1
  %42 = zext i8 %41 to i32
  %43 = load i8, ptr %4, align 1
  %44 = zext i8 %43 to i32
  %45 = sdiv i32 %42, %44
  %46 = trunc i32 %45 to i8
  %47 = zext i8 %46 to i32
  %48 = load i8, ptr %3, align 1
  %49 = zext i8 %48 to i32
  %50 = load i8, ptr %4, align 1
  %51 = zext i8 %50 to i32
  %52 = srem i32 %49, %51
  %53 = trunc i32 %52 to i8
  %54 = zext i8 %53 to i32
  %55 = call i32 (ptr, ...) @printf(ptr noundef @.str.7, i32 noundef %47, i32 noundef %54)
  br label %56

56:                                               ; preds = %40, %36, %2
  %57 = load i8, ptr %3, align 1
  %58 = zext i8 %57 to i32
  %59 = load i8, ptr %4, align 1
  %60 = zext i8 %59 to i32
  %61 = and i32 %58, %60
  %62 = trunc i32 %61 to i8
  %63 = zext i8 %62 to i32
  %64 = load i8, ptr %3, align 1
  %65 = zext i8 %64 to i32
  %66 = load i8, ptr %4, align 1
  %67 = zext i8 %66 to i32
  %68 = or i32 %65, %67
  %69 = trunc i32 %68 to i8
  %70 = zext i8 %69 to i32
  %71 = load i8, ptr %3, align 1
  %72 = zext i8 %71 to i32
  %73 = load i8, ptr %4, align 1
  %74 = zext i8 %73 to i32
  %75 = xor i32 %72, %74
  %76 = trunc i32 %75 to i8
  %77 = zext i8 %76 to i32
  %78 = load i8, ptr %3, align 1
  %79 = zext i8 %78 to i32
  %80 = xor i32 %79, -1
  %81 = trunc i32 %80 to i8
  %82 = zext i8 %81 to i32
  %83 = call i32 (ptr, ...) @printf(ptr noundef @.str.8, i32 noundef %63, i32 noundef %70, i32 noundef %77, i32 noundef %82)
  %84 = load i8, ptr %4, align 1
  %85 = zext i8 %84 to i64
  %86 = and i64 %85, 7
  %87 = trunc i64 %86 to i32
  store i32 %87, ptr %5, align 4
  %88 = load i8, ptr %3, align 1
  %89 = zext i8 %88 to i32
  %90 = load i32, ptr %5, align 4
  %91 = shl i32 %89, %90
  %92 = trunc i32 %91 to i8
  %93 = zext i8 %92 to i32
  %94 = load i8, ptr %3, align 1
  %95 = zext i8 %94 to i32
  %96 = load i32, ptr %5, align 4
  %97 = ashr i32 %95, %96
  %98 = trunc i32 %97 to i8
  %99 = zext i8 %98 to i32
  %100 = call i32 (ptr, ...) @printf(ptr noundef @.str.7, i32 noundef %93, i32 noundef %99)
  %101 = load i8, ptr %3, align 1
  %102 = zext i8 %101 to i32
  %103 = sdiv i32 %102, 7
  %104 = trunc i32 %103 to i8
  %105 = zext i8 %104 to i32
  %106 = load i8, ptr %3, align 1
  %107 = zext i8 %106 to i32
  %108 = srem i32 %107, 10
  %109 = trunc i32 %108 to i8
  %110 = zext i8 %109 to i32
  %111 = load i8, ptr %3, align 1
  %112 = zext i8 %111 to i32
  %113 = mul nsw i32 %112, 13
  %114 = trunc i32 %113 to i8
  %115 = zext i8 %114 to i32
  %116 = load i8, ptr %3, align 1
  %117 = zext i8 %116 to i32
  %118 = sdiv i32 %117, 8
  %119 = trunc i32 %118 to i8
  %120 = zext i8 %119 to i32
  %121 = call i32 (ptr, ...) @printf(ptr noundef @.str.8, i32 noundef %105, i32 noundef %110, i32 noundef %115, i32 noundef %120)
  %122 = load i8, ptr %3, align 1
  %123 = zext i8 %122 to i32
  %124 = load i8, ptr %4, align 1
  %125 = zext i8 %124 to i32
  %126 = icmp slt i32 %123, %125
  %127 = zext i1 %126 to i32
  %128 = load i8, ptr %3, align 1
  %129 = zext i8 %128 to i32
  %130 = load i8, ptr %4, align 1
  %131 = zext i8 %130 to i32
  %132 = icmp sle i32 %129, %131
  %133 = zext i1 %132 to i32
  %134 = load i8, ptr %3, align 1
  %135 = zext i8 %134 to i32
  %136 = load i8, ptr %4, align 1
  %137 = zext i8 %136 to i32
  %138 = icmp sgt i32 %135, %137
  %139 = zext i1 %138 to i32
  %140 = load i8, ptr %3, align 1
  %141 = zext i8 %140 to i32
  %142 = load i8, ptr %4, align 1
  %143 = zext i8 %142 to i32
  %144 = icmp sge i32 %141, %143
  %145 = zext i1 %144 to i32
  %146 = load i8, ptr %3, align 1
  %147 = zext i8 %146 to i32
  %148 = load i8, ptr %4, align 1
  %149 = zext i8 %148 to i32
  %150 = icmp eq i32 %147, %149
  %151 = zext i1 %150 to i32
  %152 = load i8, ptr %3, align 1
  %153 = zext i8 %152 to i32
  %154 = load i8, ptr %4, align 1
  %155 = zext i8 %154 to i32
  %156 = icmp ne i32 %153, %155
  %157 = zext i1 %156 to i32
  %158 = call i32 (ptr, ...) @printf(ptr noundef @.str.4, i32 noundef %127, i32 noundef %133, i32 noundef %139, i32 noundef %145, i32 noundef %151, i32 noundef %157)
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @s16(i16 noundef signext %0, i16 noundef signext %1) #0 {
  %3 = alloca i16, align 2
  %4 = alloca i16, align 2
  %5 = alloca i32, align 4
  store i16 %0, ptr %3, align 2
  store i16 %1, ptr %4, align 2
  %6 = load i16, ptr %3, align 2
  %7 = sext i16 %6 to i32
  %8 = load i16, ptr %4, align 2
  %9 = sext i16 %8 to i32
  %10 = call i32 (ptr, ...) @printf(ptr noundef @.str.9, i32 noundef %7, i32 noundef %9)
  %11 = load i16, ptr %3, align 2
  %12 = sext i16 %11 to i32
  %13 = load i16, ptr %4, align 2
  %14 = sext i16 %13 to i32
  %15 = add nsw i32 %12, %14
  %16 = trunc i32 %15 to i16
  %17 = sext i16 %16 to i32
  %18 = load i16, ptr %3, align 2
  %19 = sext i16 %18 to i32
  %20 = load i16, ptr %4, align 2
  %21 = sext i16 %20 to i32
  %22 = sub nsw i32 %19, %21
  %23 = trunc i32 %22 to i16
  %24 = sext i16 %23 to i32
  %25 = load i16, ptr %3, align 2
  %26 = sext i16 %25 to i32
  %27 = load i16, ptr %4, align 2
  %28 = sext i16 %27 to i32
  %29 = mul nsw i32 %26, %28
  %30 = trunc i32 %29 to i16
  %31 = sext i16 %30 to i32
  %32 = call i32 (ptr, ...) @printf(ptr noundef @.str.1, i32 noundef %17, i32 noundef %24, i32 noundef %31)
  %33 = load i16, ptr %4, align 2
  %34 = sext i16 %33 to i32
  %35 = icmp ne i32 %34, 0
  br i1 %35, label %36, label %56

36:                                               ; preds = %2
  %37 = load i16, ptr %4, align 2
  %38 = sext i16 %37 to i32
  %39 = icmp ne i32 %38, -1
  br i1 %39, label %40, label %56

40:                                               ; preds = %36
  %41 = load i16, ptr %3, align 2
  %42 = sext i16 %41 to i32
  %43 = load i16, ptr %4, align 2
  %44 = sext i16 %43 to i32
  %45 = sdiv i32 %42, %44
  %46 = trunc i32 %45 to i16
  %47 = sext i16 %46 to i32
  %48 = load i16, ptr %3, align 2
  %49 = sext i16 %48 to i32
  %50 = load i16, ptr %4, align 2
  %51 = sext i16 %50 to i32
  %52 = srem i32 %49, %51
  %53 = trunc i32 %52 to i16
  %54 = sext i16 %53 to i32
  %55 = call i32 (ptr, ...) @printf(ptr noundef @.str.2, i32 noundef %47, i32 noundef %54)
  br label %56

56:                                               ; preds = %40, %36, %2
  %57 = load i16, ptr %3, align 2
  %58 = sext i16 %57 to i32
  %59 = load i16, ptr %4, align 2
  %60 = sext i16 %59 to i32
  %61 = and i32 %58, %60
  %62 = trunc i32 %61 to i16
  %63 = sext i16 %62 to i32
  %64 = load i16, ptr %3, align 2
  %65 = sext i16 %64 to i32
  %66 = load i16, ptr %4, align 2
  %67 = sext i16 %66 to i32
  %68 = or i32 %65, %67
  %69 = trunc i32 %68 to i16
  %70 = sext i16 %69 to i32
  %71 = load i16, ptr %3, align 2
  %72 = sext i16 %71 to i32
  %73 = load i16, ptr %4, align 2
  %74 = sext i16 %73 to i32
  %75 = xor i32 %72, %74
  %76 = trunc i32 %75 to i16
  %77 = sext i16 %76 to i32
  %78 = load i16, ptr %3, align 2
  %79 = sext i16 %78 to i32
  %80 = xor i32 %79, -1
  %81 = trunc i32 %80 to i16
  %82 = sext i16 %81 to i32
  %83 = call i32 (ptr, ...) @printf(ptr noundef @.str.3, i32 noundef %63, i32 noundef %70, i32 noundef %77, i32 noundef %82)
  %84 = load i16, ptr %4, align 2
  %85 = sext i16 %84 to i64
  %86 = and i64 %85, 15
  %87 = trunc i64 %86 to i32
  store i32 %87, ptr %5, align 4
  %88 = load i16, ptr %3, align 2
  %89 = sext i16 %88 to i32
  %90 = load i32, ptr %5, align 4
  %91 = shl i32 %89, %90
  %92 = trunc i32 %91 to i16
  %93 = sext i16 %92 to i32
  %94 = load i16, ptr %3, align 2
  %95 = sext i16 %94 to i32
  %96 = load i32, ptr %5, align 4
  %97 = ashr i32 %95, %96
  %98 = trunc i32 %97 to i16
  %99 = sext i16 %98 to i32
  %100 = call i32 (ptr, ...) @printf(ptr noundef @.str.2, i32 noundef %93, i32 noundef %99)
  %101 = load i16, ptr %3, align 2
  %102 = sext i16 %101 to i32
  %103 = sdiv i32 %102, 7
  %104 = trunc i32 %103 to i16
  %105 = sext i16 %104 to i32
  %106 = load i16, ptr %3, align 2
  %107 = sext i16 %106 to i32
  %108 = srem i32 %107, 10
  %109 = trunc i32 %108 to i16
  %110 = sext i16 %109 to i32
  %111 = load i16, ptr %3, align 2
  %112 = sext i16 %111 to i32
  %113 = mul nsw i32 %112, 13
  %114 = trunc i32 %113 to i16
  %115 = sext i16 %114 to i32
  %116 = load i16, ptr %3, align 2
  %117 = sext i16 %116 to i32
  %118 = sdiv i32 %117, 8
  %119 = trunc i32 %118 to i16
  %120 = sext i16 %119 to i32
  %121 = call i32 (ptr, ...) @printf(ptr noundef @.str.3, i32 noundef %105, i32 noundef %110, i32 noundef %115, i32 noundef %120)
  %122 = load i16, ptr %3, align 2
  %123 = sext i16 %122 to i32
  %124 = load i16, ptr %4, align 2
  %125 = sext i16 %124 to i32
  %126 = icmp slt i32 %123, %125
  %127 = zext i1 %126 to i32
  %128 = load i16, ptr %3, align 2
  %129 = sext i16 %128 to i32
  %130 = load i16, ptr %4, align 2
  %131 = sext i16 %130 to i32
  %132 = icmp sle i32 %129, %131
  %133 = zext i1 %132 to i32
  %134 = load i16, ptr %3, align 2
  %135 = sext i16 %134 to i32
  %136 = load i16, ptr %4, align 2
  %137 = sext i16 %136 to i32
  %138 = icmp sgt i32 %135, %137
  %139 = zext i1 %138 to i32
  %140 = load i16, ptr %3, align 2
  %141 = sext i16 %140 to i32
  %142 = load i16, ptr %4, align 2
  %143 = sext i16 %142 to i32
  %144 = icmp sge i32 %141, %143
  %145 = zext i1 %144 to i32
  %146 = load i16, ptr %3, align 2
  %147 = sext i16 %146 to i32
  %148 = load i16, ptr %4, align 2
  %149 = sext i16 %148 to i32
  %150 = icmp eq i32 %147, %149
  %151 = zext i1 %150 to i32
  %152 = load i16, ptr %3, align 2
  %153 = sext i16 %152 to i32
  %154 = load i16, ptr %4, align 2
  %155 = sext i16 %154 to i32
  %156 = icmp ne i32 %153, %155
  %157 = zext i1 %156 to i32
  %158 = call i32 (ptr, ...) @printf(ptr noundef @.str.4, i32 noundef %127, i32 noundef %133, i32 noundef %139, i32 noundef %145, i32 noundef %151, i32 noundef %157)
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @u16(i16 noundef zeroext %0, i16 noundef zeroext %1) #0 {
  %3 = alloca i16, align 2
  %4 = alloca i16, align 2
  %5 = alloca i32, align 4
  store i16 %0, ptr %3, align 2
  store i16 %1, ptr %4, align 2
  %6 = load i16, ptr %3, align 2
  %7 = zext i16 %6 to i32
  %8 = load i16, ptr %4, align 2
  %9 = zext i16 %8 to i32
  %10 = call i32 (ptr, ...) @printf(ptr noundef @.str.10, i32 noundef %7, i32 noundef %9)
  %11 = load i16, ptr %3, align 2
  %12 = zext i16 %11 to i32
  %13 = load i16, ptr %4, align 2
  %14 = zext i16 %13 to i32
  %15 = add nsw i32 %12, %14
  %16 = trunc i32 %15 to i16
  %17 = zext i16 %16 to i32
  %18 = load i16, ptr %3, align 2
  %19 = zext i16 %18 to i32
  %20 = load i16, ptr %4, align 2
  %21 = zext i16 %20 to i32
  %22 = sub nsw i32 %19, %21
  %23 = trunc i32 %22 to i16
  %24 = zext i16 %23 to i32
  %25 = load i16, ptr %3, align 2
  %26 = zext i16 %25 to i32
  %27 = load i16, ptr %4, align 2
  %28 = zext i16 %27 to i32
  %29 = mul nsw i32 %26, %28
  %30 = trunc i32 %29 to i16
  %31 = zext i16 %30 to i32
  %32 = call i32 (ptr, ...) @printf(ptr noundef @.str.6, i32 noundef %17, i32 noundef %24, i32 noundef %31)
  %33 = load i16, ptr %4, align 2
  %34 = zext i16 %33 to i32
  %35 = icmp ne i32 %34, 0
  br i1 %35, label %36, label %56

36:                                               ; preds = %2
  %37 = load i16, ptr %4, align 2
  %38 = zext i16 %37 to i32
  %39 = icmp ne i32 %38, 65535
  br i1 %39, label %40, label %56

40:                                               ; preds = %36
  %41 = load i16, ptr %3, align 2
  %42 = zext i16 %41 to i32
  %43 = load i16, ptr %4, align 2
  %44 = zext i16 %43 to i32
  %45 = sdiv i32 %42, %44
  %46 = trunc i32 %45 to i16
  %47 = zext i16 %46 to i32
  %48 = load i16, ptr %3, align 2
  %49 = zext i16 %48 to i32
  %50 = load i16, ptr %4, align 2
  %51 = zext i16 %50 to i32
  %52 = srem i32 %49, %51
  %53 = trunc i32 %52 to i16
  %54 = zext i16 %53 to i32
  %55 = call i32 (ptr, ...) @printf(ptr noundef @.str.7, i32 noundef %47, i32 noundef %54)
  br label %56

56:                                               ; preds = %40, %36, %2
  %57 = load i16, ptr %3, align 2
  %58 = zext i16 %57 to i32
  %59 = load i16, ptr %4, align 2
  %60 = zext i16 %59 to i32
  %61 = and i32 %58, %60
  %62 = trunc i32 %61 to i16
  %63 = zext i16 %62 to i32
  %64 = load i16, ptr %3, align 2
  %65 = zext i16 %64 to i32
  %66 = load i16, ptr %4, align 2
  %67 = zext i16 %66 to i32
  %68 = or i32 %65, %67
  %69 = trunc i32 %68 to i16
  %70 = zext i16 %69 to i32
  %71 = load i16, ptr %3, align 2
  %72 = zext i16 %71 to i32
  %73 = load i16, ptr %4, align 2
  %74 = zext i16 %73 to i32
  %75 = xor i32 %72, %74
  %76 = trunc i32 %75 to i16
  %77 = zext i16 %76 to i32
  %78 = load i16, ptr %3, align 2
  %79 = zext i16 %78 to i32
  %80 = xor i32 %79, -1
  %81 = trunc i32 %80 to i16
  %82 = zext i16 %81 to i32
  %83 = call i32 (ptr, ...) @printf(ptr noundef @.str.8, i32 noundef %63, i32 noundef %70, i32 noundef %77, i32 noundef %82)
  %84 = load i16, ptr %4, align 2
  %85 = zext i16 %84 to i64
  %86 = and i64 %85, 15
  %87 = trunc i64 %86 to i32
  store i32 %87, ptr %5, align 4
  %88 = load i16, ptr %3, align 2
  %89 = zext i16 %88 to i32
  %90 = load i32, ptr %5, align 4
  %91 = shl i32 %89, %90
  %92 = trunc i32 %91 to i16
  %93 = zext i16 %92 to i32
  %94 = load i16, ptr %3, align 2
  %95 = zext i16 %94 to i32
  %96 = load i32, ptr %5, align 4
  %97 = ashr i32 %95, %96
  %98 = trunc i32 %97 to i16
  %99 = zext i16 %98 to i32
  %100 = call i32 (ptr, ...) @printf(ptr noundef @.str.7, i32 noundef %93, i32 noundef %99)
  %101 = load i16, ptr %3, align 2
  %102 = zext i16 %101 to i32
  %103 = sdiv i32 %102, 7
  %104 = trunc i32 %103 to i16
  %105 = zext i16 %104 to i32
  %106 = load i16, ptr %3, align 2
  %107 = zext i16 %106 to i32
  %108 = srem i32 %107, 10
  %109 = trunc i32 %108 to i16
  %110 = zext i16 %109 to i32
  %111 = load i16, ptr %3, align 2
  %112 = zext i16 %111 to i32
  %113 = mul nsw i32 %112, 13
  %114 = trunc i32 %113 to i16
  %115 = zext i16 %114 to i32
  %116 = load i16, ptr %3, align 2
  %117 = zext i16 %116 to i32
  %118 = sdiv i32 %117, 8
  %119 = trunc i32 %118 to i16
  %120 = zext i16 %119 to i32
  %121 = call i32 (ptr, ...) @printf(ptr noundef @.str.8, i32 noundef %105, i32 noundef %110, i32 noundef %115, i32 noundef %120)
  %122 = load i16, ptr %3, align 2
  %123 = zext i16 %122 to i32
  %124 = load i16, ptr %4, align 2
  %125 = zext i16 %124 to i32
  %126 = icmp slt i32 %123, %125
  %127 = zext i1 %126 to i32
  %128 = load i16, ptr %3, align 2
  %129 = zext i16 %128 to i32
  %130 = load i16, ptr %4, align 2
  %131 = zext i16 %130 to i32
  %132 = icmp sle i32 %129, %131
  %133 = zext i1 %132 to i32
  %134 = load i16, ptr %3, align 2
  %135 = zext i16 %134 to i32
  %136 = load i16, ptr %4, align 2
  %137 = zext i16 %136 to i32
  %138 = icmp sgt i32 %135, %137
  %139 = zext i1 %138 to i32
  %140 = load i16, ptr %3, align 2
  %141 = zext i16 %140 to i32
  %142 = load i16, ptr %4, align 2
  %143 = zext i16 %142 to i32
  %144 = icmp sge i32 %141, %143
  %145 = zext i1 %144 to i32
  %146 = load i16, ptr %3, align 2
  %147 = zext i16 %146 to i32
  %148 = load i16, ptr %4, align 2
  %149 = zext i16 %148 to i32
  %150 = icmp eq i32 %147, %149
  %151 = zext i1 %150 to i32
  %152 = load i16, ptr %3, align 2
  %153 = zext i16 %152 to i32
  %154 = load i16, ptr %4, align 2
  %155 = zext i16 %154 to i32
  %156 = icmp ne i32 %153, %155
  %157 = zext i1 %156 to i32
  %158 = call i32 (ptr, ...) @printf(ptr noundef @.str.4, i32 noundef %127, i32 noundef %133, i32 noundef %139, i32 noundef %145, i32 noundef %151, i32 noundef %157)
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @s32(i32 noundef %0, i32 noundef %1) #0 {
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  %5 = alloca i32, align 4
  store i32 %0, ptr %3, align 4
  store i32 %1, ptr %4, align 4
  %6 = load i32, ptr %3, align 4
  %7 = load i32, ptr %4, align 4
  %8 = call i32 (ptr, ...) @printf(ptr noundef @.str.11, i32 noundef %6, i32 noundef %7)
  %9 = load i32, ptr %3, align 4
  %10 = load i32, ptr %4, align 4
  %11 = add nsw i32 %9, %10
  %12 = load i32, ptr %3, align 4
  %13 = load i32, ptr %4, align 4
  %14 = sub nsw i32 %12, %13
  %15 = load i32, ptr %3, align 4
  %16 = load i32, ptr %4, align 4
  %17 = mul nsw i32 %15, %16
  %18 = call i32 (ptr, ...) @printf(ptr noundef @.str.1, i32 noundef %11, i32 noundef %14, i32 noundef %17)
  %19 = load i32, ptr %4, align 4
  %20 = icmp ne i32 %19, 0
  br i1 %20, label %21, label %32

21:                                               ; preds = %2
  %22 = load i32, ptr %4, align 4
  %23 = icmp ne i32 %22, -1
  br i1 %23, label %24, label %32

24:                                               ; preds = %21
  %25 = load i32, ptr %3, align 4
  %26 = load i32, ptr %4, align 4
  %27 = sdiv i32 %25, %26
  %28 = load i32, ptr %3, align 4
  %29 = load i32, ptr %4, align 4
  %30 = srem i32 %28, %29
  %31 = call i32 (ptr, ...) @printf(ptr noundef @.str.2, i32 noundef %27, i32 noundef %30)
  br label %32

32:                                               ; preds = %24, %21, %2
  %33 = load i32, ptr %3, align 4
  %34 = load i32, ptr %4, align 4
  %35 = and i32 %33, %34
  %36 = load i32, ptr %3, align 4
  %37 = load i32, ptr %4, align 4
  %38 = or i32 %36, %37
  %39 = load i32, ptr %3, align 4
  %40 = load i32, ptr %4, align 4
  %41 = xor i32 %39, %40
  %42 = load i32, ptr %3, align 4
  %43 = xor i32 %42, -1
  %44 = call i32 (ptr, ...) @printf(ptr noundef @.str.3, i32 noundef %35, i32 noundef %38, i32 noundef %41, i32 noundef %43)
  %45 = load i32, ptr %4, align 4
  %46 = sext i32 %45 to i64
  %47 = and i64 %46, 31
  %48 = trunc i64 %47 to i32
  store i32 %48, ptr %5, align 4
  %49 = load i32, ptr %3, align 4
  %50 = load i32, ptr %5, align 4
  %51 = shl i32 %49, %50
  %52 = load i32, ptr %3, align 4
  %53 = load i32, ptr %5, align 4
  %54 = ashr i32 %52, %53
  %55 = call i32 (ptr, ...) @printf(ptr noundef @.str.2, i32 noundef %51, i32 noundef %54)
  %56 = load i32, ptr %3, align 4
  %57 = sdiv i32 %56, 7
  %58 = load i32, ptr %3, align 4
  %59 = srem i32 %58, 10
  %60 = load i32, ptr %3, align 4
  %61 = mul nsw i32 %60, 13
  %62 = load i32, ptr %3, align 4
  %63 = sdiv i32 %62, 8
  %64 = call i32 (ptr, ...) @printf(ptr noundef @.str.3, i32 noundef %57, i32 noundef %59, i32 noundef %61, i32 noundef %63)
  %65 = load i32, ptr %3, align 4
  %66 = load i32, ptr %4, align 4
  %67 = icmp slt i32 %65, %66
  %68 = zext i1 %67 to i32
  %69 = load i32, ptr %3, align 4
  %70 = load i32, ptr %4, align 4
  %71 = icmp sle i32 %69, %70
  %72 = zext i1 %71 to i32
  %73 = load i32, ptr %3, align 4
  %74 = load i32, ptr %4, align 4
  %75 = icmp sgt i32 %73, %74
  %76 = zext i1 %75 to i32
  %77 = load i32, ptr %3, align 4
  %78 = load i32, ptr %4, align 4
  %79 = icmp sge i32 %77, %78
  %80 = zext i1 %79 to i32
  %81 = load i32, ptr %3, align 4
  %82 = load i32, ptr %4, align 4
  %83 = icmp eq i32 %81, %82
  %84 = zext i1 %83 to i32
  %85 = load i32, ptr %3, align 4
  %86 = load i32, ptr %4, align 4
  %87 = icmp ne i32 %85, %86
  %88 = zext i1 %87 to i32
  %89 = call i32 (ptr, ...) @printf(ptr noundef @.str.4, i32 noundef %68, i32 noundef %72, i32 noundef %76, i32 noundef %80, i32 noundef %84, i32 noundef %88)
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @u32(i32 noundef %0, i32 noundef %1) #0 {
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  %5 = alloca i32, align 4
  store i32 %0, ptr %3, align 4
  store i32 %1, ptr %4, align 4
  %6 = load i32, ptr %3, align 4
  %7 = load i32, ptr %4, align 4
  %8 = call i32 (ptr, ...) @printf(ptr noundef @.str.12, i32 noundef %6, i32 noundef %7)
  %9 = load i32, ptr %3, align 4
  %10 = load i32, ptr %4, align 4
  %11 = add i32 %9, %10
  %12 = load i32, ptr %3, align 4
  %13 = load i32, ptr %4, align 4
  %14 = sub i32 %12, %13
  %15 = load i32, ptr %3, align 4
  %16 = load i32, ptr %4, align 4
  %17 = mul i32 %15, %16
  %18 = call i32 (ptr, ...) @printf(ptr noundef @.str.6, i32 noundef %11, i32 noundef %14, i32 noundef %17)
  %19 = load i32, ptr %4, align 4
  %20 = icmp ne i32 %19, 0
  br i1 %20, label %21, label %32

21:                                               ; preds = %2
  %22 = load i32, ptr %4, align 4
  %23 = icmp ne i32 %22, -1
  br i1 %23, label %24, label %32

24:                                               ; preds = %21
  %25 = load i32, ptr %3, align 4
  %26 = load i32, ptr %4, align 4
  %27 = udiv i32 %25, %26
  %28 = load i32, ptr %3, align 4
  %29 = load i32, ptr %4, align 4
  %30 = urem i32 %28, %29
  %31 = call i32 (ptr, ...) @printf(ptr noundef @.str.7, i32 noundef %27, i32 noundef %30)
  br label %32

32:                                               ; preds = %24, %21, %2
  %33 = load i32, ptr %3, align 4
  %34 = load i32, ptr %4, align 4
  %35 = and i32 %33, %34
  %36 = load i32, ptr %3, align 4
  %37 = load i32, ptr %4, align 4
  %38 = or i32 %36, %37
  %39 = load i32, ptr %3, align 4
  %40 = load i32, ptr %4, align 4
  %41 = xor i32 %39, %40
  %42 = load i32, ptr %3, align 4
  %43 = xor i32 %42, -1
  %44 = call i32 (ptr, ...) @printf(ptr noundef @.str.8, i32 noundef %35, i32 noundef %38, i32 noundef %41, i32 noundef %43)
  %45 = load i32, ptr %4, align 4
  %46 = zext i32 %45 to i64
  %47 = and i64 %46, 31
  %48 = trunc i64 %47 to i32
  store i32 %48, ptr %5, align 4
  %49 = load i32, ptr %3, align 4
  %50 = load i32, ptr %5, align 4
  %51 = shl i32 %49, %50
  %52 = load i32, ptr %3, align 4
  %53 = load i32, ptr %5, align 4
  %54 = lshr i32 %52, %53
  %55 = call i32 (ptr, ...) @printf(ptr noundef @.str.7, i32 noundef %51, i32 noundef %54)
  %56 = load i32, ptr %3, align 4
  %57 = udiv i32 %56, 7
  %58 = load i32, ptr %3, align 4
  %59 = urem i32 %58, 10
  %60 = load i32, ptr %3, align 4
  %61 = mul i32 %60, 13
  %62 = load i32, ptr %3, align 4
  %63 = udiv i32 %62, 8
  %64 = call i32 (ptr, ...) @printf(ptr noundef @.str.8, i32 noundef %57, i32 noundef %59, i32 noundef %61, i32 noundef %63)
  %65 = load i32, ptr %3, align 4
  %66 = load i32, ptr %4, align 4
  %67 = icmp ult i32 %65, %66
  %68 = zext i1 %67 to i32
  %69 = load i32, ptr %3, align 4
  %70 = load i32, ptr %4, align 4
  %71 = icmp ule i32 %69, %70
  %72 = zext i1 %71 to i32
  %73 = load i32, ptr %3, align 4
  %74 = load i32, ptr %4, align 4
  %75 = icmp ugt i32 %73, %74
  %76 = zext i1 %75 to i32
  %77 = load i32, ptr %3, align 4
  %78 = load i32, ptr %4, align 4
  %79 = icmp uge i32 %77, %78
  %80 = zext i1 %79 to i32
  %81 = load i32, ptr %3, align 4
  %82 = load i32, ptr %4, align 4
  %83 = icmp eq i32 %81, %82
  %84 = zext i1 %83 to i32
  %85 = load i32, ptr %3, align 4
  %86 = load i32, ptr %4, align 4
  %87 = icmp ne i32 %85, %86
  %88 = zext i1 %87 to i32
  %89 = call i32 (ptr, ...) @printf(ptr noundef @.str.4, i32 noundef %68, i32 noundef %72, i32 noundef %76, i32 noundef %80, i32 noundef %84, i32 noundef %88)
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @s64(i64 noundef %0, i64 noundef %1) #0 {
  %3 = alloca i64, align 8
  %4 = alloca i64, align 8
  %5 = alloca i32, align 4
  store i64 %0, ptr %3, align 8
  store i64 %1, ptr %4, align 8
  %6 = load i64, ptr %3, align 8
  %7 = load i64, ptr %4, align 8
  %8 = call i32 (ptr, ...) @printf(ptr noundef @.str.13, i64 noundef %6, i64 noundef %7)
  %9 = load i64, ptr %3, align 8
  %10 = load i64, ptr %4, align 8
  %11 = add nsw i64 %9, %10
  %12 = load i64, ptr %3, align 8
  %13 = load i64, ptr %4, align 8
  %14 = sub nsw i64 %12, %13
  %15 = load i64, ptr %3, align 8
  %16 = load i64, ptr %4, align 8
  %17 = mul nsw i64 %15, %16
  %18 = call i32 (ptr, ...) @printf(ptr noundef @.str.14, i64 noundef %11, i64 noundef %14, i64 noundef %17)
  %19 = load i64, ptr %4, align 8
  %20 = icmp ne i64 %19, 0
  br i1 %20, label %21, label %32

21:                                               ; preds = %2
  %22 = load i64, ptr %4, align 8
  %23 = icmp ne i64 %22, -1
  br i1 %23, label %24, label %32

24:                                               ; preds = %21
  %25 = load i64, ptr %3, align 8
  %26 = load i64, ptr %4, align 8
  %27 = sdiv i64 %25, %26
  %28 = load i64, ptr %3, align 8
  %29 = load i64, ptr %4, align 8
  %30 = srem i64 %28, %29
  %31 = call i32 (ptr, ...) @printf(ptr noundef @.str.15, i64 noundef %27, i64 noundef %30)
  br label %32

32:                                               ; preds = %24, %21, %2
  %33 = load i64, ptr %3, align 8
  %34 = load i64, ptr %4, align 8
  %35 = and i64 %33, %34
  %36 = load i64, ptr %3, align 8
  %37 = load i64, ptr %4, align 8
  %38 = or i64 %36, %37
  %39 = load i64, ptr %3, align 8
  %40 = load i64, ptr %4, align 8
  %41 = xor i64 %39, %40
  %42 = load i64, ptr %3, align 8
  %43 = xor i64 %42, -1
  %44 = call i32 (ptr, ...) @printf(ptr noundef @.str.16, i64 noundef %35, i64 noundef %38, i64 noundef %41, i64 noundef %43)
  %45 = load i64, ptr %4, align 8
  %46 = and i64 %45, 63
  %47 = trunc i64 %46 to i32
  store i32 %47, ptr %5, align 4
  %48 = load i64, ptr %3, align 8
  %49 = load i32, ptr %5, align 4
  %50 = zext i32 %49 to i64
  %51 = shl i64 %48, %50
  %52 = load i64, ptr %3, align 8
  %53 = load i32, ptr %5, align 4
  %54 = zext i32 %53 to i64
  %55 = ashr i64 %52, %54
  %56 = call i32 (ptr, ...) @printf(ptr noundef @.str.15, i64 noundef %51, i64 noundef %55)
  %57 = load i64, ptr %3, align 8
  %58 = sdiv i64 %57, 7
  %59 = load i64, ptr %3, align 8
  %60 = srem i64 %59, 10
  %61 = load i64, ptr %3, align 8
  %62 = mul nsw i64 %61, 13
  %63 = load i64, ptr %3, align 8
  %64 = sdiv i64 %63, 8
  %65 = call i32 (ptr, ...) @printf(ptr noundef @.str.16, i64 noundef %58, i64 noundef %60, i64 noundef %62, i64 noundef %64)
  %66 = load i64, ptr %3, align 8
  %67 = load i64, ptr %4, align 8
  %68 = icmp slt i64 %66, %67
  %69 = zext i1 %68 to i32
  %70 = load i64, ptr %3, align 8
  %71 = load i64, ptr %4, align 8
  %72 = icmp sle i64 %70, %71
  %73 = zext i1 %72 to i32
  %74 = load i64, ptr %3, align 8
  %75 = load i64, ptr %4, align 8
  %76 = icmp sgt i64 %74, %75
  %77 = zext i1 %76 to i32
  %78 = load i64, ptr %3, align 8
  %79 = load i64, ptr %4, align 8
  %80 = icmp sge i64 %78, %79
  %81 = zext i1 %80 to i32
  %82 = load i64, ptr %3, align 8
  %83 = load i64, ptr %4, align 8
  %84 = icmp eq i64 %82, %83
  %85 = zext i1 %84 to i32
  %86 = load i64, ptr %3, align 8
  %87 = load i64, ptr %4, align 8
  %88 = icmp ne i64 %86, %87
  %89 = zext i1 %88 to i32
  %90 = call i32 (ptr, ...) @printf(ptr noundef @.str.4, i32 noundef %69, i32 noundef %73, i32 noundef %77, i32 noundef %81, i32 noundef %85, i32 noundef %89)
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @u64(i64 noundef %0, i64 noundef %1) #0 {
  %3 = alloca i64, align 8
  %4 = alloca i64, align 8
  %5 = alloca i32, align 4
  store i64 %0, ptr %3, align 8
  store i64 %1, ptr %4, align 8
  %6 = load i64, ptr %3, align 8
  %7 = load i64, ptr %4, align 8
  %8 = call i32 (ptr, ...) @printf(ptr noundef @.str.17, i64 noundef %6, i64 noundef %7)
  %9 = load i64, ptr %3, align 8
  %10 = load i64, ptr %4, align 8
  %11 = add i64 %9, %10
  %12 = load i64, ptr %3, align 8
  %13 = load i64, ptr %4, align 8
  %14 = sub i64 %12, %13
  %15 = load i64, ptr %3, align 8
  %16 = load i64, ptr %4, align 8
  %17 = mul i64 %15, %16
  %18 = call i32 (ptr, ...) @printf(ptr noundef @.str.18, i64 noundef %11, i64 noundef %14, i64 noundef %17)
  %19 = load i64, ptr %4, align 8
  %20 = icmp ne i64 %19, 0
  br i1 %20, label %21, label %32

21:                                               ; preds = %2
  %22 = load i64, ptr %4, align 8
  %23 = icmp ne i64 %22, -1
  br i1 %23, label %24, label %32

24:                                               ; preds = %21
  %25 = load i64, ptr %3, align 8
  %26 = load i64, ptr %4, align 8
  %27 = udiv i64 %25, %26
  %28 = load i64, ptr %3, align 8
  %29 = load i64, ptr %4, align 8
  %30 = urem i64 %28, %29
  %31 = call i32 (ptr, ...) @printf(ptr noundef @.str.19, i64 noundef %27, i64 noundef %30)
  br label %32

32:                                               ; preds = %24, %21, %2
  %33 = load i64, ptr %3, align 8
  %34 = load i64, ptr %4, align 8
  %35 = and i64 %33, %34
  %36 = load i64, ptr %3, align 8
  %37 = load i64, ptr %4, align 8
  %38 = or i64 %36, %37
  %39 = load i64, ptr %3, align 8
  %40 = load i64, ptr %4, align 8
  %41 = xor i64 %39, %40
  %42 = load i64, ptr %3, align 8
  %43 = xor i64 %42, -1
  %44 = call i32 (ptr, ...) @printf(ptr noundef @.str.20, i64 noundef %35, i64 noundef %38, i64 noundef %41, i64 noundef %43)
  %45 = load i64, ptr %4, align 8
  %46 = and i64 %45, 63
  %47 = trunc i64 %46 to i32
  store i32 %47, ptr %5, align 4
  %48 = load i64, ptr %3, align 8
  %49 = load i32, ptr %5, align 4
  %50 = zext i32 %49 to i64
  %51 = shl i64 %48, %50
  %52 = load i64, ptr %3, align 8
  %53 = load i32, ptr %5, align 4
  %54 = zext i32 %53 to i64
  %55 = lshr i64 %52, %54
  %56 = call i32 (ptr, ...) @printf(ptr noundef @.str.19, i64 noundef %51, i64 noundef %55)
  %57 = load i64, ptr %3, align 8
  %58 = udiv i64 %57, 7
  %59 = load i64, ptr %3, align 8
  %60 = urem i64 %59, 10
  %61 = load i64, ptr %3, align 8
  %62 = mul i64 %61, 13
  %63 = load i64, ptr %3, align 8
  %64 = udiv i64 %63, 8
  %65 = call i32 (ptr, ...) @printf(ptr noundef @.str.20, i64 noundef %58, i64 noundef %60, i64 noundef %62, i64 noundef %64)
  %66 = load i64, ptr %3, align 8
  %67 = load i64, ptr %4, align 8
  %68 = icmp ult i64 %66, %67
  %69 = zext i1 %68 to i32
  %70 = load i64, ptr %3, align 8
  %71 = load i64, ptr %4, align 8
  %72 = icmp ule i64 %70, %71
  %73 = zext i1 %72 to i32
  %74 = load i64, ptr %3, align 8
  %75 = load i64, ptr %4, align 8
  %76 = icmp ugt i64 %74, %75
  %77 = zext i1 %76 to i32
  %78 = load i64, ptr %3, align 8
  %79 = load i64, ptr %4, align 8
  %80 = icmp uge i64 %78, %79
  %81 = zext i1 %80 to i32
  %82 = load i64, ptr %3, align 8
  %83 = load i64, ptr %4, align 8
  %84 = icmp eq i64 %82, %83
  %85 = zext i1 %84 to i32
  %86 = load i64, ptr %3, align 8
  %87 = load i64, ptr %4, align 8
  %88 = icmp ne i64 %86, %87
  %89 = zext i1 %88 to i32
  %90 = call i32 (ptr, ...) @printf(ptr noundef @.str.4, i32 noundef %69, i32 noundef %73, i32 noundef %77, i32 noundef %81, i32 noundef %85, i32 noundef %89)
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @w(i64 noundef %0, i64 noundef %1, i64 noundef %2, i64 noundef %3) #0 {
  %5 = alloca i128, align 16
  %6 = alloca i128, align 16
  %7 = alloca i128, align 16
  %8 = alloca i128, align 16
  %9 = alloca i128, align 16
  %10 = alloca i128, align 16
  %11 = alloca i128, align 16
  %12 = alloca i128, align 16
  %13 = alloca i128, align 16
  %14 = alloca i128, align 16
  %15 = alloca i128, align 16
  %16 = alloca i128, align 16
  %17 = alloca i32, align 4
  %18 = alloca i128, align 16
  %19 = alloca i128, align 16
  %20 = alloca i128, align 16
  %21 = alloca i128, align 16
  %22 = alloca i128, align 16
  %23 = getelementptr inbounds { i64, i64 }, ptr %5, i32 0, i32 0
  store i64 %0, ptr %23, align 16
  %24 = getelementptr inbounds { i64, i64 }, ptr %5, i32 0, i32 1
  store i64 %1, ptr %24, align 8
  %25 = load i128, ptr %5, align 16
  %26 = getelementptr inbounds { i64, i64 }, ptr %6, i32 0, i32 0
  store i64 %2, ptr %26, align 16
  %27 = getelementptr inbounds { i64, i64 }, ptr %6, i32 0, i32 1
  store i64 %3, ptr %27, align 8
  %28 = load i128, ptr %6, align 16
  store i128 %25, ptr %7, align 16
  store i128 %28, ptr %8, align 16
  %29 = load i128, ptr %7, align 16
  store i128 %29, ptr %9, align 16
  %30 = getelementptr inbounds { i64, i64 }, ptr %9, i32 0, i32 0
  %31 = load i64, ptr %30, align 16
  %32 = getelementptr inbounds { i64, i64 }, ptr %9, i32 0, i32 1
  %33 = load i64, ptr %32, align 8
  call void @p128(ptr noundef @.str.21, i64 noundef %31, i64 noundef %33)
  %34 = load i128, ptr %7, align 16
  %35 = load i128, ptr %8, align 16
  %36 = add i128 %34, %35
  store i128 %36, ptr %10, align 16
  %37 = getelementptr inbounds { i64, i64 }, ptr %10, i32 0, i32 0
  %38 = load i64, ptr %37, align 16
  %39 = getelementptr inbounds { i64, i64 }, ptr %10, i32 0, i32 1
  %40 = load i64, ptr %39, align 8
  call void @p128(ptr noundef @.str.22, i64 noundef %38, i64 noundef %40)
  %41 = load i128, ptr %7, align 16
  %42 = load i128, ptr %8, align 16
  %43 = sub i128 %41, %42
  store i128 %43, ptr %11, align 16
  %44 = getelementptr inbounds { i64, i64 }, ptr %11, i32 0, i32 0
  %45 = load i64, ptr %44, align 16
  %46 = getelementptr inbounds { i64, i64 }, ptr %11, i32 0, i32 1
  %47 = load i64, ptr %46, align 8
  call void @p128(ptr noundef @.str.23, i64 noundef %45, i64 noundef %47)
  %48 = load i128, ptr %7, align 16
  %49 = load i128, ptr %8, align 16
  %50 = mul i128 %48, %49
  store i128 %50, ptr %12, align 16
  %51 = getelementptr inbounds { i64, i64 }, ptr %12, i32 0, i32 0
  %52 = load i64, ptr %51, align 16
  %53 = getelementptr inbounds { i64, i64 }, ptr %12, i32 0, i32 1
  %54 = load i64, ptr %53, align 8
  call void @p128(ptr noundef @.str.24, i64 noundef %52, i64 noundef %54)
  %55 = load i128, ptr %8, align 16
  %56 = icmp ne i128 %55, 0
  br i1 %56, label %57, label %86

57:                                               ; preds = %4
  %58 = load i128, ptr %7, align 16
  %59 = load i128, ptr %8, align 16
  %60 = udiv i128 %58, %59
  store i128 %60, ptr %13, align 16
  %61 = getelementptr inbounds { i64, i64 }, ptr %13, i32 0, i32 0
  %62 = load i64, ptr %61, align 16
  %63 = getelementptr inbounds { i64, i64 }, ptr %13, i32 0, i32 1
  %64 = load i64, ptr %63, align 8
  call void @p128(ptr noundef @.str.25, i64 noundef %62, i64 noundef %64)
  %65 = load i128, ptr %7, align 16
  %66 = load i128, ptr %8, align 16
  %67 = urem i128 %65, %66
  store i128 %67, ptr %14, align 16
  %68 = getelementptr inbounds { i64, i64 }, ptr %14, i32 0, i32 0
  %69 = load i64, ptr %68, align 16
  %70 = getelementptr inbounds { i64, i64 }, ptr %14, i32 0, i32 1
  %71 = load i64, ptr %70, align 8
  call void @p128(ptr noundef @.str.26, i64 noundef %69, i64 noundef %71)
  %72 = load i128, ptr %7, align 16
  %73 = load i128, ptr %8, align 16
  %74 = sdiv i128 %72, %73
  store i128 %74, ptr %15, align 16
  %75 = getelementptr inbounds { i64, i64 }, ptr %15, i32 0, i32 0
  %76 = load i64, ptr %75, align 16
  %77 = getelementptr inbounds { i64, i64 }, ptr %15, i32 0, i32 1
  %78 = load i64, ptr %77, align 8
  call void @p128(ptr noundef @.str.27, i64 noundef %76, i64 noundef %78)
  %79 = load i128, ptr %7, align 16
  %80 = load i128, ptr %8, align 16
  %81 = srem i128 %79, %80
  store i128 %81, ptr %16, align 16
  %82 = getelementptr inbounds { i64, i64 }, ptr %16, i32 0, i32 0
  %83 = load i64, ptr %82, align 16
  %84 = getelementptr inbounds { i64, i64 }, ptr %16, i32 0, i32 1
  %85 = load i64, ptr %84, align 8
  call void @p128(ptr noundef @.str.28, i64 noundef %83, i64 noundef %85)
  br label %86

86:                                               ; preds = %57, %4
  %87 = load i128, ptr %8, align 16
  %88 = and i128 %87, 127
  %89 = trunc i128 %88 to i32
  store i32 %89, ptr %17, align 4
  %90 = load i128, ptr %7, align 16
  %91 = load i32, ptr %17, align 4
  %92 = zext i32 %91 to i128
  %93 = shl i128 %90, %92
  store i128 %93, ptr %18, align 16
  %94 = getelementptr inbounds { i64, i64 }, ptr %18, i32 0, i32 0
  %95 = load i64, ptr %94, align 16
  %96 = getelementptr inbounds { i64, i64 }, ptr %18, i32 0, i32 1
  %97 = load i64, ptr %96, align 8
  call void @p128(ptr noundef @.str.29, i64 noundef %95, i64 noundef %97)
  %98 = load i128, ptr %7, align 16
  %99 = load i32, ptr %17, align 4
  %100 = zext i32 %99 to i128
  %101 = lshr i128 %98, %100
  store i128 %101, ptr %19, align 16
  %102 = getelementptr inbounds { i64, i64 }, ptr %19, i32 0, i32 0
  %103 = load i64, ptr %102, align 16
  %104 = getelementptr inbounds { i64, i64 }, ptr %19, i32 0, i32 1
  %105 = load i64, ptr %104, align 8
  call void @p128(ptr noundef @.str.30, i64 noundef %103, i64 noundef %105)
  %106 = load i128, ptr %7, align 16
  %107 = load i32, ptr %17, align 4
  %108 = zext i32 %107 to i128
  %109 = ashr i128 %106, %108
  store i128 %109, ptr %20, align 16
  %110 = getelementptr inbounds { i64, i64 }, ptr %20, i32 0, i32 0
  %111 = load i64, ptr %110, align 16
  %112 = getelementptr inbounds { i64, i64 }, ptr %20, i32 0, i32 1
  %113 = load i64, ptr %112, align 8
  call void @p128(ptr noundef @.str.31, i64 noundef %111, i64 noundef %113)
  %114 = load i128, ptr %7, align 16
  %115 = shl i128 %114, 65
  %116 = load i128, ptr %7, align 16
  %117 = lshr i128 %116, 3
  %118 = or i128 %115, %117
  store i128 %118, ptr %21, align 16
  %119 = getelementptr inbounds { i64, i64 }, ptr %21, i32 0, i32 0
  %120 = load i64, ptr %119, align 16
  %121 = getelementptr inbounds { i64, i64 }, ptr %21, i32 0, i32 1
  %122 = load i64, ptr %121, align 8
  call void @p128(ptr noundef @.str.32, i64 noundef %120, i64 noundef %122)
  %123 = load i128, ptr %7, align 16
  %124 = ashr i128 %123, 70
  store i128 %124, ptr %22, align 16
  %125 = getelementptr inbounds { i64, i64 }, ptr %22, i32 0, i32 0
  %126 = load i64, ptr %125, align 16
  %127 = getelementptr inbounds { i64, i64 }, ptr %22, i32 0, i32 1
  %128 = load i64, ptr %127, align 8
  call void @p128(ptr noundef @.str.33, i64 noundef %126, i64 noundef %128)
  %129 = load i128, ptr %7, align 16
  %130 = load i128, ptr %8, align 16
  %131 = icmp ult i128 %129, %130
  %132 = zext i1 %131 to i32
  %133 = load i128, ptr %7, align 16
  %134 = load i128, ptr %8, align 16
  %135 = icmp ule i128 %133, %134
  %136 = zext i1 %135 to i32
  %137 = load i128, ptr %7, align 16
  %138 = load i128, ptr %8, align 16
  %139 = icmp ugt i128 %137, %138
  %140 = zext i1 %139 to i32
  %141 = load i128, ptr %7, align 16
  %142 = load i128, ptr %8, align 16
  %143 = icmp uge i128 %141, %142
  %144 = zext i1 %143 to i32
  %145 = load i128, ptr %7, align 16
  %146 = load i128, ptr %8, align 16
  %147 = icmp eq i128 %145, %146
  %148 = zext i1 %147 to i32
  %149 = load i128, ptr %7, align 16
  %150 = load i128, ptr %8, align 16
  %151 = icmp ne i128 %149, %150
  %152 = zext i1 %151 to i32
  %153 = load i128, ptr %7, align 16
  %154 = load i128, ptr %8, align 16
  %155 = icmp slt i128 %153, %154
  %156 = zext i1 %155 to i32
  %157 = load i128, ptr %7, align 16
  %158 = load i128, ptr %8, align 16
  %159 = icmp sge i128 %157, %158
  %160 = zext i1 %159 to i32
  %161 = call i32 (ptr, ...) @printf(ptr noundef @.str.34, i32 noundef %132, i32 noundef %136, i32 noundef %140, i32 noundef %144, i32 noundef %148, i32 noundef %152, i32 noundef %156, i32 noundef %160)
  %162 = load i128, ptr %7, align 16
  %163 = uitofp i128 %162 to double
  %164 = load i128, ptr %7, align 16
  %165 = sitofp i128 %164 to double
  %166 = load i128, ptr %8, align 16
  %167 = sitofp i128 %166 to float
  %168 = fpext float %167 to double
  %169 = call i32 (ptr, ...) @printf(ptr noundef @.str.35, double noundef %163, double noundef %165, double noundef %168)
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define internal void @p128(ptr noundef %0, i64 noundef %1, i64 noundef %2) #0 {
  %4 = alloca i128, align 16
  %5 = alloca ptr, align 8
  %6 = alloca i128, align 16
  %7 = getelementptr inbounds { i64, i64 }, ptr %4, i32 0, i32 0
  store i64 %1, ptr %7, align 16
  %8 = getelementptr inbounds { i64, i64 }, ptr %4, i32 0, i32 1
  store i64 %2, ptr %8, align 8
  %9 = load i128, ptr %4, align 16
  store ptr %0, ptr %5, align 8
  store i128 %9, ptr %6, align 16
  %10 = load ptr, ptr %5, align 8
  %11 = load i128, ptr %6, align 16
  %12 = lshr i128 %11, 64
  %13 = trunc i128 %12 to i64
  %14 = load i128, ptr %6, align 16
  %15 = trunc i128 %14 to i64
  %16 = call i32 (ptr, ...) @printf(ptr noundef @.str.45, ptr noundef %10, i64 noundef %13, i64 noundef %15)
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @sw(i32 noundef %0) #0 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %3, align 4
  %4 = load i32, ptr %3, align 4
  switch i32 %4, label %16 [
    i32 0, label %5
    i32 1, label %6
    i32 2, label %7
    i32 3, label %8
    i32 5, label %11
    i32 6, label %12
    i32 900, label %13
    i32 -7, label %14
    i32 1000000, label %15
  ]

5:                                                ; preds = %1
  store i32 5, ptr %2, align 4
  br label %17

6:                                                ; preds = %1
  store i32 7, ptr %2, align 4
  br label %17

7:                                                ; preds = %1
  store i32 1, ptr %2, align 4
  br label %17

8:                                                ; preds = %1
  %9 = load i32, ptr %3, align 4
  %10 = mul nsw i32 %9, 3
  store i32 %10, ptr %2, align 4
  br label %17

11:                                               ; preds = %1
  store i32 11, ptr %2, align 4
  br label %17

12:                                               ; preds = %1
  store i32 2, ptr %2, align 4
  br label %17

13:                                               ; preds = %1
  store i32 9, ptr %2, align 4
  br label %17

14:                                               ; preds = %1
  store i32 77, ptr %2, align 4
  br label %17

15:                                               ; preds = %1
  store i32 3, ptr %2, align 4
  br label %17

16:                                               ; preds = %1
  store i32 -1, ptr %2, align 4
  br label %17

17:                                               ; preds = %16, %15, %14, %13, %12, %11, %8, %7, %6, %5
  %18 = load i32, ptr %2, align 4
  ret i32 %18
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i64 @sparse(i64 noundef %0) #0 {
  %2 = alloca i64, align 8
  %3 = alloca i64, align 8
  store i64 %0, ptr %3, align 8
  %4 = load i64, ptr %3, align 8
  switch i64 %4, label %9 [
    i64 1, label %5
    i64 100000, label %6
    i64 -5000000000, label %7
    i64 70000000000, label %8
  ]

5:                                                ; preds = %1
  store i64 5, ptr %2, align 8
  br label %10

6:                                                ; preds = %1
  store i64 7, ptr %2, align 8
  br label %10

7:                                                ; preds = %1
  store i64 1, ptr %2, align 8
  br label %10

8:                                                ; preds = %1
  store i64 2, ptr %2, align 8
  br label %10

9:                                                ; preds = %1
  store i64 0, ptr %2, align 8
  br label %10

10:                                               ; preds = %9, %8, %7, %6, %5
  %11 = load i64, ptr %2, align 8
  ret i64 %11
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local void @bits(ptr noundef %0, i32 noundef %1) #0 {
  %3 = alloca ptr, align 8
  %4 = alloca i32, align 4
  store ptr %0, ptr %3, align 8
  store i32 %1, ptr %4, align 4
  %5 = load i32, ptr %4, align 4
  %6 = load ptr, ptr %3, align 8
  %7 = load i64, ptr %6, align 8
  %8 = and i64 %7, 7
  %9 = trunc i64 %8 to i32
  %10 = add nsw i32 %9, %5
  %11 = zext i32 %10 to i64
  %12 = load i64, ptr %6, align 8
  %13 = and i64 %11, 7
  %14 = and i64 %12, -8
  %15 = or i64 %14, %13
  store i64 %15, ptr %6, align 8
  %16 = trunc i64 %13 to i32
  %17 = load i32, ptr %4, align 4
  %18 = load ptr, ptr %3, align 8
  %19 = load i64, ptr %18, align 8
  %20 = shl i64 %19, 56
  %21 = ashr i64 %20, 59
  %22 = trunc i64 %21 to i32
  %23 = sub nsw i32 %22, %17
  %24 = zext i32 %23 to i64
  %25 = load i64, ptr %18, align 8
  %26 = and i64 %24, 31
  %27 = shl i64 %26, 3
  %28 = and i64 %25, -249
  %29 = or i64 %28, %27
  store i64 %29, ptr %18, align 8
  %30 = shl i64 %26, 59
  %31 = ashr i64 %30, 59
  %32 = trunc i64 %31 to i32
  %33 = load ptr, ptr %3, align 8
  %34 = load i64, ptr %33, align 8
  %35 = lshr i64 %34, 8
  %36 = and i64 %35, 8589934591
  %37 = mul i64 %36, 3
  %38 = load i32, ptr %4, align 4
  %39 = sext i32 %38 to i64
  %40 = add i64 %37, %39
  %41 = load ptr, ptr %3, align 8
  %42 = load i64, ptr %41, align 8
  %43 = and i64 %40, 8589934591
  %44 = shl i64 %43, 8
  %45 = and i64 %42, -2199023255297
  %46 = or i64 %45, %44
  store i64 %46, ptr %41, align 8
  %47 = load ptr, ptr %3, align 8
  %48 = load i64, ptr %47, align 8
  %49 = shl i64 %48, 22
  %50 = ashr i64 %49, 63
  %51 = trunc i64 %50 to i32
  %52 = xor i32 %51, 1
  %53 = zext i32 %52 to i64
  %54 = load i64, ptr %47, align 8
  %55 = and i64 %53, 1
  %56 = shl i64 %55, 41
  %57 = and i64 %54, -2199023255553
  %58 = or i64 %57, %56
  store i64 %58, ptr %47, align 8
  %59 = shl i64 %55, 63
  %60 = ashr i64 %59, 63
  %61 = trunc i64 %60 to i32
  %62 = load ptr, ptr %3, align 8
  %63 = load i64, ptr %62, align 8
  %64 = and i64 %63, 7
  %65 = trunc i64 %64 to i32
  %66 = load ptr, ptr %3, align 8
  %67 = load i64, ptr %66, align 8
  %68 = shl i64 %67, 56
  %69 = ashr i64 %68, 59
  %70 = trunc i64 %69 to i32
  %71 = load ptr, ptr %3, align 8
  %72 = load i64, ptr %71, align 8
  %73 = lshr i64 %72, 8
  %74 = and i64 %73, 8589934591
  %75 = load ptr, ptr %3, align 8
  %76 = load i64, ptr %75, align 8
  %77 = shl i64 %76, 22
  %78 = ashr i64 %77, 63
  %79 = trunc i64 %78 to i32
  %80 = call i32 (ptr, ...) @printf(ptr noundef @.str.36, i32 noundef %65, i32 noundef %70, i64 noundef %74, i32 noundef %79)
  ret void
}

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @main() #0 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i64, align 8
  %4 = alloca i64, align 8
  %5 = alloca i128, align 16
  %6 = alloca i128, align 16
  %7 = alloca i32, align 4
  %8 = alloca i64, align 8
  %9 = alloca i32, align 4
  %10 = alloca [12 x i32], align 16
  %11 = alloca i32, align 4
  %12 = alloca [5 x i64], align 16
  %13 = alloca i32, align 4
  %14 = alloca %struct.bf, align 8
  %15 = alloca i32, align 4
  store i32 0, ptr %1, align 4
  store i32 0, ptr %2, align 4
  br label %16

16:                                               ; preds = %166, %0
  %17 = load i32, ptr %2, align 4
  %18 = icmp slt i32 %17, 40
  br i1 %18, label %19, label %169

19:                                               ; preds = %16
  %20 = call i64 @rnd()
  store i64 %20, ptr %3, align 8
  %21 = call i64 @rnd()
  store i64 %21, ptr %4, align 8
  %22 = load i32, ptr %2, align 4
  %23 = srem i32 %22, 5
  %24 = icmp eq i32 %23, 0
  br i1 %24, label %25, label %27

25:                                               ; preds = %19
  %26 = load i64, ptr %3, align 8
  store i64 %26, ptr %4, align 8
  br label %27

27:                                               ; preds = %25, %19
  %28 = load i32, ptr %2, align 4
  %29 = srem i32 %28, 7
  %30 = icmp eq i32 %29, 0
  br i1 %30, label %31, label %34

31:                                               ; preds = %27
  %32 = load i64, ptr %4, align 8
  %33 = lshr i64 %32, 60
  store i64 %33, ptr %4, align 8
  br label %34

34:                                               ; preds = %31, %27
  %35 = load i64, ptr %3, align 8
  %36 = trunc i64 %35 to i8
  %37 = load i64, ptr %4, align 8
  %38 = trunc i64 %37 to i8
  call void @s8(i8 noundef signext %36, i8 noundef signext %38)
  %39 = load i64, ptr %3, align 8
  %40 = trunc i64 %39 to i8
  %41 = load i64, ptr %4, align 8
  %42 = trunc i64 %41 to i8
  call void @u8(i8 noundef zeroext %40, i8 noundef zeroext %42)
  %43 = load i64, ptr %3, align 8
  %44 = trunc i64 %43 to i16
  %45 = load i64, ptr %4, align 8
  %46 = trunc i64 %45 to i16
  call void @s16(i16 noundef signext %44, i16 noundef signext %46)
  %47 = load i64, ptr %3, align 8
  %48 = trunc i64 %47 to i16
  %49 = load i64, ptr %4, align 8
  %50 = trunc i64 %49 to i16
  call void @u16(i16 noundef zeroext %48, i16 noundef zeroext %50)
  %51 = load i64, ptr %3, align 8
  %52 = trunc i64 %51 to i32
  %53 = load i64, ptr %4, align 8
  %54 = trunc i64 %53 to i32
  call void @s32(i32 noundef %52, i32 noundef %54)
  %55 = load i64, ptr %3, align 8
  %56 = trunc i64 %55 to i32
  %57 = load i64, ptr %4, align 8
  %58 = trunc i64 %57 to i32
  call void @u32(i32 noundef %56, i32 noundef %58)
  %59 = load i64, ptr %3, align 8
  %60 = load i64, ptr %4, align 8
  call void @s64(i64 noundef %59, i64 noundef %60)
  %61 = load i64, ptr %3, align 8
  %62 = load i64, ptr %4, align 8
  call void @u64(i64 noundef %61, i64 noundef %62)
  %63 = load i64, ptr %3, align 8
  %64 = zext i64 %63 to i128
  %65 = shl i128 %64, 64
  %66 = load i64, ptr %4, align 8
  %67 = zext i64 %66 to i128
  %68 = or i128 %65, %67
  %69 = load i32, ptr %2, align 4
  %70 = srem i32 %69, 3
  %71 = icmp ne i32 %70, 0
  br i1 %71, label %72, label %73

72:                                               ; preds = %34
  br label %75

73:                                               ; preds = %34
  %74 = call i64 @rnd()
  br label %75

75:                                               ; preds = %73, %72
  %76 = phi i64 [ 0, %72 ], [ %74, %73 ]
  %77 = zext i64 %76 to i128
  %78 = shl i128 %77, 64
  %79 = load i64, ptr %4, align 8
  %80 = load i32, ptr %2, align 4
  %81 = and i32 %80, 31
  %82 = zext i32 %81 to i64
  %83 = lshr i64 %79, %82
  %84 = zext i64 %83 to i128
  %85 = or i128 %78, %84
  store i128 %68, ptr %5, align 16
  %86 = getelementptr inbounds { i64, i64 }, ptr %5, i32 0, i32 0
  %87 = load i64, ptr %86, align 16
  %88 = getelementptr inbounds { i64, i64 }, ptr %5, i32 0, i32 1
  %89 = load i64, ptr %88, align 8
  store i128 %85, ptr %6, align 16
  %90 = getelementptr inbounds { i64, i64 }, ptr %6, i32 0, i32 0
  %91 = load i64, ptr %90, align 16
  %92 = getelementptr inbounds { i64, i64 }, ptr %6, i32 0, i32 1
  %93 = load i64, ptr %92, align 8
  call void @w(i64 noundef %87, i64 noundef %89, i64 noundef %91, i64 noundef %93)
  %94 = load i64, ptr %3, align 8
  %95 = call i64 @llvm.ctpop.i64(i64 %94)
  %96 = trunc i64 %95 to i32
  %97 = load i64, ptr %3, align 8
  %98 = or i64 %97, 1
  %99 = call i64 @llvm.ctlz.i64(i64 %98, i1 true)
  %100 = trunc i64 %99 to i32
  %101 = load i64, ptr %3, align 8
  %102 = or i64 %101, -9223372036854775808
  %103 = call i64 @llvm.cttz.i64(i64 %102, i1 true)
  %104 = trunc i64 %103 to i32
  %105 = load i64, ptr %4, align 8
  %106 = trunc i64 %105 to i32
  %107 = or i32 %106, 1
  %108 = call i32 @llvm.ctlz.i32(i32 %107, i1 true)
  %109 = load i64, ptr %4, align 8
  %110 = trunc i64 %109 to i32
  %111 = or i32 %110, -2147483648
  %112 = call i32 @llvm.cttz.i32(i32 %111, i1 true)
  %113 = call i32 (ptr, ...) @printf(ptr noundef @.str.37, i32 noundef %96, i32 noundef %100, i32 noundef %104, i32 noundef %108, i32 noundef %112)
  %114 = load i64, ptr %3, align 8
  %115 = call i64 @llvm.bswap.i64(i64 %114)
  %116 = load i64, ptr %3, align 8
  %117 = trunc i64 %116 to i32
  %118 = call i32 @llvm.bswap.i32(i32 %117)
  %119 = load i64, ptr %3, align 8
  %120 = trunc i64 %119 to i16
  %121 = call i16 @llvm.bswap.i16(i16 %120)
  %122 = zext i16 %121 to i32
  %123 = call i32 (ptr, ...) @printf(ptr noundef @.str.38, i64 noundef %115, i32 noundef %118, i32 noundef %122)
  %124 = load i64, ptr %3, align 8
  %125 = trunc i64 %124 to i32
  %126 = load i64, ptr %4, align 8
  %127 = trunc i64 %126 to i32
  %128 = call { i32, i1 } @llvm.sadd.with.overflow.i32(i32 %125, i32 %127)
  %129 = extractvalue { i32, i1 } %128, 1
  %130 = extractvalue { i32, i1 } %128, 0
  store i32 %130, ptr %7, align 4
  %131 = zext i1 %129 to i32
  %132 = call i32 (ptr, ...) @printf(ptr noundef @.str.39, i32 noundef %131)
  %133 = load i32, ptr %7, align 4
  %134 = call i32 (ptr, ...) @printf(ptr noundef @.str.40, i32 noundef %133)
  %135 = load i64, ptr %3, align 8
  %136 = trunc i64 %135 to i32
  %137 = load i64, ptr %4, align 8
  %138 = trunc i64 %137 to i32
  %139 = call { i32, i1 } @llvm.smul.with.overflow.i32(i32 %136, i32 %138)
  %140 = extractvalue { i32, i1 } %139, 1
  %141 = extractvalue { i32, i1 } %139, 0
  store i32 %141, ptr %7, align 4
  %142 = zext i1 %140 to i32
  %143 = call i32 (ptr, ...) @printf(ptr noundef @.str.40, i32 noundef %142)
  %144 = load i64, ptr %3, align 8
  %145 = load i32, ptr %2, align 4
  %146 = and i32 %145, 31
  %147 = zext i32 %146 to i64
  %148 = ashr i64 %144, %147
  %149 = load i64, ptr %4, align 8
  %150 = ashr i64 %149, 33
  %151 = call { i64, i1 } @llvm.smul.with.overflow.i64(i64 %148, i64 %150)
  %152 = extractvalue { i64, i1 } %151, 1
  %153 = extractvalue { i64, i1 } %151, 0
  store i64 %153, ptr %8, align 8
  %154 = zext i1 %152 to i32
  %155 = call i32 (ptr, ...) @printf(ptr noundef @.str.40, i32 noundef %154)
  %156 = load i64, ptr %8, align 8
  %157 = load i64, ptr %3, align 8
  %158 = trunc i64 %157 to i32
  %159 = load i64, ptr %4, align 8
  %160 = trunc i64 %159 to i32
  %161 = call { i32, i1 } @llvm.usub.with.overflow.i32(i32 %158, i32 %160)
  %162 = extractvalue { i32, i1 } %161, 1
  %163 = extractvalue { i32, i1 } %161, 0
  store i32 %163, ptr %9, align 4
  %164 = zext i1 %162 to i32
  %165 = call i32 (ptr, ...) @printf(ptr noundef @.str.41, i64 noundef %156, i32 noundef %164)
  br label %166

166:                                              ; preds = %75
  %167 = load i32, ptr %2, align 4
  %168 = add nsw i32 %167, 1
  store i32 %168, ptr %2, align 4
  br label %16, !llvm.loop !6

169:                                              ; preds = %16
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 %10, ptr align 16 @__const.main.xs, i64 48, i1 false)
  store i32 0, ptr %11, align 4
  br label %170

170:                                              ; preds = %180, %169
  %171 = load i32, ptr %11, align 4
  %172 = icmp slt i32 %171, 12
  br i1 %172, label %173, label %183

173:                                              ; preds = %170
  %174 = load i32, ptr %11, align 4
  %175 = sext i32 %174 to i64
  %176 = getelementptr inbounds [12 x i32], ptr %10, i64 0, i64 %175
  %177 = load i32, ptr %176, align 4
  %178 = call i32 @sw(i32 noundef %177)
  %179 = call i32 (ptr, ...) @printf(ptr noundef @.str.42, i32 noundef %178)
  br label %180

180:                                              ; preds = %173
  %181 = load i32, ptr %11, align 4
  %182 = add nsw i32 %181, 1
  store i32 %182, ptr %11, align 4
  br label %170, !llvm.loop !8

183:                                              ; preds = %170
  call void @llvm.memset.p0.i64(ptr align 16 %12, i8 0, i64 40, i1 false)
  %184 = getelementptr inbounds [5 x i64], ptr %12, i32 0, i32 0
  store i64 1, ptr %184, align 16
  %185 = getelementptr inbounds [5 x i64], ptr %12, i32 0, i32 1
  store i64 100000, ptr %185, align 8
  %186 = getelementptr inbounds [5 x i64], ptr %12, i32 0, i32 2
  store i64 -5000000000, ptr %186, align 16
  %187 = getelementptr inbounds [5 x i64], ptr %12, i32 0, i32 3
  store i64 70000000000, ptr %187, align 8
  %188 = getelementptr inbounds [5 x i64], ptr %12, i32 0, i32 4
  store i64 3, ptr %188, align 16
  store i32 0, ptr %13, align 4
  br label %189

189:                                              ; preds = %199, %183
  %190 = load i32, ptr %13, align 4
  %191 = icmp slt i32 %190, 5
  br i1 %191, label %192, label %202

192:                                              ; preds = %189
  %193 = load i32, ptr %13, align 4
  %194 = sext i32 %193 to i64
  %195 = getelementptr inbounds [5 x i64], ptr %12, i64 0, i64 %194
  %196 = load i64, ptr %195, align 8
  %197 = call i64 @sparse(i64 noundef %196)
  %198 = call i32 (ptr, ...) @printf(ptr noundef @.str.43, i64 noundef %197)
  br label %199

199:                                              ; preds = %192
  %200 = load i32, ptr %13, align 4
  %201 = add nsw i32 %200, 1
  store i32 %201, ptr %13, align 4
  br label %189, !llvm.loop !9

202:                                              ; preds = %189
  %203 = call i32 @puts(ptr noundef @.str.44)
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %14, ptr align 8 @__const.main.f, i64 8, i1 false)
  store i32 0, ptr %15, align 4
  br label %204

204:                                              ; preds = %209, %202
  %205 = load i32, ptr %15, align 4
  %206 = icmp slt i32 %205, 10
  br i1 %206, label %207, label %212

207:                                              ; preds = %204
  %208 = load i32, ptr %15, align 4
  call void @bits(ptr noundef %14, i32 noundef %208)
  br label %209

209:                                              ; preds = %207
  %210 = load i32, ptr %15, align 4
  %211 = add nsw i32 %210, 1
  store i32 %211, ptr %15, align 4
  br label %204, !llvm.loop !10

212:                                              ; preds = %204
  %213 = load i32, ptr %1, align 4
  ret i32 %213
}

; Function Attrs: noinline nounwind optnone uwtable
define internal i64 @rnd() #0 {
  %1 = load i64, ptr @seed, align 8
  %2 = shl i64 %1, 13
  %3 = load i64, ptr @seed, align 8
  %4 = xor i64 %3, %2
  store i64 %4, ptr @seed, align 8
  %5 = load i64, ptr @seed, align 8
  %6 = lshr i64 %5, 7
  %7 = load i64, ptr @seed, align 8
  %8 = xor i64 %7, %6
  store i64 %8, ptr @seed, align 8
  %9 = load i64, ptr @seed, align 8
  %10 = shl i64 %9, 17
  %11 = load i64, ptr @seed, align 8
  %12 = xor i64 %11, %10
  store i64 %12, ptr @seed, align 8
  %13 = load i64, ptr @seed, align 8
  ret i64 %13
}

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i64 @llvm.ctpop.i64(i64) #2

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i64 @llvm.ctlz.i64(i64, i1 immarg) #2

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i64 @llvm.cttz.i64(i64, i1 immarg) #2

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.ctlz.i32(i32, i1 immarg) #2

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.cttz.i32(i32, i1 immarg) #2

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i64 @llvm.bswap.i64(i64) #2

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.bswap.i32(i32) #2

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i16 @llvm.bswap.i16(i16) #2

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare { i32, i1 } @llvm.sadd.with.overflow.i32(i32, i32) #2

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare { i32, i1 } @llvm.smul.with.overflow.i32(i32, i32) #2

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare { i64, i1 } @llvm.smul.with.overflow.i64(i64, i64) #2

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare { i32, i1 } @llvm.usub.with.overflow.i32(i32, i32) #2

; Function Attrs: nocallback nofree nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias nocapture writeonly, ptr noalias nocapture readonly, i64, i1 immarg) #3

; Function Attrs: nocallback nofree nounwind willreturn memory(argmem: write)
declare void @llvm.memset.p0.i64(ptr nocapture writeonly, i8, i64, i1 immarg) #4

declare i32 @puts(ptr noundef) #1

attributes #0 = { noinline nounwind optnone uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { nocallback nofree nosync nounwind speculatable willreturn memory(none) }
attributes #3 = { nocallback nofree nounwind willreturn memory(argmem: readwrite) }
attributes #4 = { nocallback nofree nounwind willreturn memory(argmem: write) }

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
