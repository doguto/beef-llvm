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

; Function Attrs: nofree noinline nosync nounwind memory(none) uwtable
define dso_local i32 @add(i32 noundef %0, i32 noundef %1) local_unnamed_addr #0 {
  %3 = tail call i32 asm "addl $1, $0", "=r,r,0,~{cc},~{dirflag},~{fpsr},~{flags}"(i32 %1, i32 %0) #13, !srcloc !5
  ret i32 %3
}

; Function Attrs: noinline nounwind memory(read, argmem: readwrite) uwtable
define dso_local i64 @multiply(i64 noundef %0, i64 noundef %1, ptr nocapture noundef writeonly %2) local_unnamed_addr #1 {
  %4 = tail call { i64, i64 } asm "mulq $3", "={ax},={dx},{ax},rm,~{cc},~{dirflag},~{fpsr},~{flags}"(i64 %0, i64 %1) #14, !srcloc !6
  %5 = extractvalue { i64, i64 } %4, 0
  %6 = extractvalue { i64, i64 } %4, 1
  store i64 %6, ptr %2, align 8, !tbaa !7
  ret i64 %5
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture) #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture) #2

; Function Attrs: noinline nounwind memory(argmem: write) uwtable
define dso_local i32 @divide(i32 noundef %0, i32 noundef %1, ptr nocapture noundef writeonly %2) local_unnamed_addr #3 {
  %4 = tail call { i32, i32 } asm "cltd\0A\09idivl $3", "=&{ax},=&{dx},0,r,~{dirflag},~{fpsr},~{flags}"(i32 %0, i32 %1) #13, !srcloc !11
  %5 = extractvalue { i32, i32 } %4, 0
  %6 = extractvalue { i32, i32 } %4, 1
  store i32 %6, ptr %2, align 4, !tbaa !12
  ret i32 %5
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @memory(ptr noundef %0, i64 noundef %1, i32 noundef %2) local_unnamed_addr #4 {
  %4 = getelementptr inbounds i32, ptr %0, i64 %1
  tail call void asm sideeffect "addl $1, $0\0A\09incl $2", "=*m,ri,*m,*m,~{memory},~{dirflag},~{fpsr},~{flags}"(ptr elementtype(i32) %4, i32 %2, ptr nonnull elementtype(i32) @counter, ptr elementtype(i32) %4) #15, !srcloc !14
  ret void
}

; Function Attrs: nofree noinline nosync nounwind memory(none) uwtable
define dso_local i32 @modifiers(i32 noundef %0) local_unnamed_addr #0 {
  %2 = alloca i32, align 4
  %3 = tail call i32 asm "movb ${1:b}, ${0:b}\0A\09movzbl ${1:h}, ${0:k}\0A\09movw ${0:w}, ${0:w}\0A\09movq ${0:q}, ${0:q}", "=Q,Q,~{dirflag},~{fpsr},~{flags}"(i32 %0) #13, !srcloc !15
  %4 = call i8 asm "setnz $0 # ${1:c} ${2:a} ${1:n}", "=q,i,r,~{dirflag},~{fpsr},~{flags}"(i32 12, ptr nonnull %2) #13, !srcloc !16
  %5 = tail call i32 asm "leal ${1:c}($0), $0", "=r,i,0,~{dirflag},~{fpsr},~{flags}"(i32 100, i32 %3) #13, !srcloc !17
  %6 = tail call i32 asm "addl $$${1:n}, $0", "=r,i,0,~{dirflag},~{fpsr},~{flags}"(i32 7, i32 %5) #13, !srcloc !18
  ret i32 %6
}

; Function Attrs: noinline nounwind memory(inaccessiblemem: write) uwtable
define dso_local i32 @flags(i32 noundef %0, i32 noundef %1) local_unnamed_addr #5 {
  %3 = tail call { i8, i8, i32 } asm "cmpl $4, $3", "={@ccb},={@ccz},={@ccs},r,r,~{dirflag},~{fpsr},~{flags}"(i32 %0, i32 %1) #13, !srcloc !19
  %4 = extractvalue { i8, i8, i32 } %3, 0
  %5 = extractvalue { i8, i8, i32 } %3, 1
  %6 = extractvalue { i8, i8, i32 } %3, 2
  %7 = icmp ult i8 %4, 2
  tail call void @llvm.assume(i1 %7)
  %8 = icmp ult i8 %5, 2
  tail call void @llvm.assume(i1 %8)
  %9 = icmp ult i32 %6, 2
  tail call void @llvm.assume(i1 %9)
  %10 = shl nuw nsw i8 %5, 1
  %11 = or disjoint i8 %10, %4
  %12 = zext nneg i8 %11 to i32
  %13 = shl nuw nsw i32 %6, 2
  %14 = or disjoint i32 %13, %12
  ret i32 %14
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write)
declare void @llvm.assume(i1 noundef) #6

; Function Attrs: noinline nounwind memory(read, argmem: readwrite) uwtable
define dso_local double @vectors(double noundef %0, float noundef %1, <2 x i64> noundef %2, ptr nocapture noundef writeonly %3) local_unnamed_addr #7 {
  %5 = tail call double asm "addsd $2, $0", "=x,0,x,~{xmm3},~{dirflag},~{fpsr},~{flags}"(double %0, double %0) #13, !srcloc !20
  %6 = tail call float asm "mulss $1, $0", "=x,xm,0,~{dirflag},~{fpsr},~{flags}"(float %1, float 5.000000e-01) #14, !srcloc !21
  %7 = tail call <2 x i64> asm "paddd $1, $0", "=x,x,0,~{dirflag},~{fpsr},~{flags}"(<2 x i64> %2, <2 x i64> %2) #13, !srcloc !22
  %8 = bitcast <2 x i64> %7 to <4 x i32>
  %9 = extractelement <4 x i32> %8, i64 0
  %10 = extractelement <4 x i32> %8, i64 1
  %11 = extractelement <4 x i32> %8, i64 2
  %12 = extractelement <4 x i32> %8, i64 3
  %13 = mul nsw i32 %10, 10
  %14 = add nsw i32 %13, %9
  %15 = mul nsw i32 %11, 100
  %16 = add nsw i32 %14, %15
  %17 = mul nsw i32 %12, 1000
  %18 = add nsw i32 %16, %17
  store i32 %18, ptr %3, align 4, !tbaa !12
  %19 = fpext float %6 to double
  %20 = fadd double %5, %19
  ret double %20
}

; Function Attrs: noinline nounwind uwtable
define dso_local noundef i32 @jump(i32 noundef %0) local_unnamed_addr #4 {
  callbr void asm sideeffect "testl $0, $0\0A\09jz ${1:l}\0A\09js ${2:l}", "r,!i,!i,~{cc},~{dirflag},~{fpsr},~{flags}"(i32 %0) #15
          to label %4 [label %2, label %3], !srcloc !23

2:                                                ; preds = %1
  br label %4

3:                                                ; preds = %1
  br label %4

4:                                                ; preds = %1, %3, %2
  %5 = phi i32 [ -1, %3 ], [ 0, %2 ], [ 1, %1 ]
  ret i32 %5
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @clobbers(i32 noundef %0, i32 noundef %1, i32 noundef %2, i32 noundef %3) local_unnamed_addr #4 {
  tail call void asm sideeffect "xorl %ebx, %ebx\0A\09xorl %r12d, %r12d\0A\09xorl %r13d, %r13d\0A\09xorl %r14d, %r14d\0A\09xorl %r15d, %r15d\0A\09xorl %eax, %eax\0A\09xorl %ecx, %ecx\0A\09xorl %edx, %edx\0A\09xorl %esi, %esi\0A\09xorl %edi, %edi", "~{rax},~{rbx},~{rcx},~{rdx},~{rsi},~{rdi},~{r12},~{r13},~{r14},~{r15},~{cc},~{dirflag},~{fpsr},~{flags}"() #15, !srcloc !24
  %5 = mul nsw i32 %2, 3
  %6 = mul i32 %0, 5
  %7 = mul i32 %2, 6
  %8 = mul i32 %2, 7
  %9 = shl i32 %0, 3
  %10 = add i32 %8, 4
  %11 = add i32 %10, %9
  %12 = mul i32 %11, %3
  %13 = add i32 %6, 2
  %14 = add i32 %13, %7
  %15 = mul i32 %14, %1
  %16 = add i32 %5, %0
  %17 = add i32 %16, %15
  %18 = add i32 %17, %12
  ret i32 %18
}

; Function Attrs: nofree noinline nosync nounwind memory(none) uwtable
define dso_local i64 @loop(i64 noundef %0) local_unnamed_addr #0 {
  %2 = tail call { i64, i64 } asm "1:\09addq $1, $0\0A\09decq $1\0A\09jnz 1b", "=r,={cx},0,1,~{cc},~{dirflag},~{fpsr},~{flags}"(i64 0, i64 %0) #13, !srcloc !25
  %3 = extractvalue { i64, i64 } %2, 0
  ret i64 %3
}

; Function Attrs: noinline nounwind uwtable
define dso_local i64 @call(i64 noundef %0, i64 noundef %1) local_unnamed_addr #4 {
  %3 = tail call { i64, i64, i64 } asm "call ${3:P}", "={ax},={di},={si},i,1,2,~{rcx},~{rdx},~{r8},~{r9},~{r10},~{r11},~{cc},~{memory},~{dirflag},~{fpsr},~{flags}"(ptr nonnull @callee, i64 %0, i64 %1) #15, !srcloc !26
  %4 = extractvalue { i64, i64, i64 } %3, 0
  ret i64 %4
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define internal i64 @callee(i64 noundef %0, i64 noundef %1) #8 {
  %3 = mul nsw i64 %0, 100
  %4 = add nsw i64 %3, %1
  ret i64 %4
}

; Function Attrs: nofree noinline nosync nounwind memory(none) uwtable
define dso_local i32 @aggregate(i32 %0) local_unnamed_addr #0 {
  %2 = tail call i32 asm "roll $$16, $0", "=r,0,~{dirflag},~{fpsr},~{flags}"(i32 %0) #13, !srcloc !27
  ret i32 %2
}

; Function Attrs: nofree noinline nosync nounwind memory(none) uwtable
define dso_local { i64, i64 } @wide(i64 noundef %0, i64 noundef %1) local_unnamed_addr #0 {
  %3 = zext i64 %1 to i128
  %4 = shl nuw i128 %3, 64
  %5 = zext i64 %0 to i128
  %6 = or disjoint i128 %4, %5
  %7 = tail call i128 asm "xchgq %rax, %rdx", "=A,0,~{dirflag},~{fpsr},~{flags}"(i128 %6) #13, !srcloc !28
  %8 = trunc i128 %7 to i64
  %9 = lshr i128 %7, 64
  %10 = trunc i128 %9 to i64
  %11 = insertvalue { i64, i64 } poison, i64 %8, 0
  %12 = insertvalue { i64, i64 } %11, i64 %10, 1
  ret { i64, i64 } %12
}

; Function Attrs: nofree noinline nosync nounwind memory(none) uwtable
define dso_local ptr @section() local_unnamed_addr #0 {
  %1 = tail call ptr asm ".pushsection .rodata.text,\22a\22,@progbits\0A.Ltext${:uid}:\0A\09.asciz \22from a section\22\0A.popsection\0A\09leaq .Ltext${:uid}(%rip), $0", "=r,~{dirflag},~{fpsr},~{flags}"() #13, !srcloc !29
  ret ptr %1
}

; Function Attrs: nofree noinline nounwind memory(read) uwtable
define dso_local i32 @variants(i32 noundef %0) local_unnamed_addr #9 {
  %2 = tail call i32 asm "$(addl $1, $0$|add $0, $1$)", "=r,imr,0,~{dirflag},~{fpsr},~{flags}"(i32 9, i32 %0) #14, !srcloc !30
  ret i32 %2
}

; Function Attrs: nounwind uwtable
define dso_local noundef i32 @main() local_unnamed_addr #10 {
  %1 = alloca i64, align 8
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  call void @llvm.lifetime.start.p0(i64 8, ptr nonnull %1) #15
  call void @llvm.lifetime.start.p0(i64 4, ptr nonnull %2) #15
  call void @llvm.lifetime.start.p0(i64 4, ptr nonnull %3) #15
  %4 = tail call i32 @module_function(i32 noundef 4) #15
  %5 = tail call i32 @add(i32 noundef 3, i32 noundef 4)
  %6 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %4, i32 noundef %5)
  %7 = call i64 @multiply(i64 noundef 81985529216486895, i64 noundef -81985529216486896, ptr noundef nonnull %1)
  %8 = load i64, ptr %1, align 8, !tbaa !7
  %9 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.1, i64 noundef %7, i64 noundef %8)
  %10 = call i32 @divide(i32 noundef -100, i32 noundef 7, ptr noundef nonnull %2)
  %11 = load i32, ptr %2, align 4, !tbaa !12
  %12 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %10, i32 noundef %11)
  tail call void @memory(ptr noundef nonnull @table, i64 noundef 2, i32 noundef 5)
  %13 = load i32, ptr getelementptr inbounds ([4 x i32], ptr @table, i64 0, i64 2), align 8, !tbaa !12
  %14 = load i32, ptr @counter, align 4, !tbaa !12
  %15 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %13, i32 noundef %14)
  %16 = tail call i32 @modifiers(i32 noundef 4660)
  %17 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.2, i32 noundef %16)
  %18 = tail call i32 @flags(i32 noundef 1, i32 noundef 2), !range !31
  %19 = tail call i32 @flags(i32 noundef 2, i32 noundef 2), !range !31
  %20 = tail call i32 @flags(i32 noundef 3, i32 noundef 2), !range !31
  %21 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.3, i32 noundef %18, i32 noundef %19, i32 noundef %20)
  %22 = call double @vectors(double noundef 1.250000e+00, float noundef 3.000000e+00, <2 x i64> noundef <i64 8589934593, i64 17179869187>, ptr noundef nonnull %3)
  %23 = load i32, ptr %3, align 4, !tbaa !12
  %24 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.4, double noundef %22, i32 noundef %23)
  %25 = tail call i32 @jump(i32 noundef 0), !range !32
  %26 = tail call i32 @jump(i32 noundef -5), !range !32
  %27 = tail call i32 @jump(i32 noundef 5), !range !32
  %28 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.3, i32 noundef %25, i32 noundef %26, i32 noundef %27)
  %29 = tail call i32 @clobbers(i32 noundef 1, i32 noundef 2, i32 noundef 3, i32 noundef 4)
  %30 = tail call i64 @loop(i64 noundef 10)
  %31 = tail call i64 @call(i64 noundef 12, i64 noundef 34)
  %32 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.5, i32 noundef %29, i64 noundef %30, i64 noundef %31)
  %33 = tail call i32 @aggregate(i32 131073)
  %34 = tail call { i64, i64 } @wide(i64 noundef 9, i64 noundef 7)
  %35 = extractvalue { i64, i64 } %34, 0
  %36 = extractvalue { i64, i64 } %34, 1
  %37 = shl i32 %33, 16
  %38 = ashr exact i32 %37, 16
  %39 = ashr i32 %33, 16
  %40 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.6, i32 noundef %38, i32 noundef %39, i64 noundef %35, i64 noundef %36)
  %41 = tail call ptr @section()
  %42 = tail call i32 @variants(i32 noundef 1)
  %43 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str.7, ptr noundef %41, i32 noundef %42)
  call void @llvm.lifetime.end.p0(i64 4, ptr nonnull %3) #15
  call void @llvm.lifetime.end.p0(i64 4, ptr nonnull %2) #15
  call void @llvm.lifetime.end.p0(i64 8, ptr nonnull %1) #15
  ret i32 0
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr nocapture noundef readonly, ...) local_unnamed_addr #11

declare i32 @module_function(i32 noundef) local_unnamed_addr #12

attributes #0 = { nofree noinline nosync nounwind memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { noinline nounwind memory(read, argmem: readwrite) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #3 = { noinline nounwind memory(argmem: write) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { noinline nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #5 = { noinline nounwind memory(inaccessiblemem: write) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #6 = { mustprogress nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write) }
attributes #7 = { noinline nounwind memory(read, argmem: readwrite) uwtable "min-legal-vector-width"="128" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #8 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #9 = { nofree noinline nounwind memory(read) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #10 = { nounwind uwtable "min-legal-vector-width"="128" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #11 = { nofree nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #12 = { "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #13 = { nounwind memory(none) }
attributes #14 = { nounwind memory(read) }
attributes #15 = { nounwind }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 1, !"wchar_size", i32 4}
!1 = !{i32 8, !"PIC Level", i32 2}
!2 = !{i32 7, !"PIE Level", i32 2}
!3 = !{i32 7, !"uwtable", i32 2}
!4 = !{!"Ubuntu clang version 18.1.3 (1ubuntu1)"}
!5 = !{i64 509}
!6 = !{i64 658}
!7 = !{!8, !8, i64 0}
!8 = !{!"long", !9, i64 0}
!9 = !{!"omnipotent char", !10, i64 0}
!10 = !{!"Simple C/C++ TBAA"}
!11 = !{i64 807, i64 814}
!12 = !{!13, !13, i64 0}
!13 = !{!"int", !9, i64 0}
!14 = !{i64 974, i64 988}
!15 = !{i64 1129, i64 1145, i64 1164, i64 1181}
!16 = !{i64 1233}
!17 = !{i64 1300}
!18 = !{i64 1356}
!19 = !{i64 1502}
!20 = !{i64 1753}
!21 = !{i64 1820}
!22 = !{i64 1869}
!23 = !{i64 2100, i64 2115, i64 2130}
!24 = !{i64 2358, i64 2378, i64 2401, i64 2424, i64 2447, i64 2470, i64 2491, i64 2517, i64 2538, i64 2559}
!25 = !{i64 2792, i64 2810, i64 2821}
!26 = !{i64 3013}
!27 = !{i64 3240}
!28 = !{i64 3355}
!29 = !{i64 3475, i64 3519, i64 3530, i64 3559, i64 3572}
!30 = !{i64 3672}
!31 = !{i32 0, i32 8}
!32 = !{i32 -1, i32 2}
