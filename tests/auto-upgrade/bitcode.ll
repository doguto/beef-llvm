; Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
; under the Apache License v2.0 with LLVM Exceptions.
; See LICENSE for license information.
; SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
; Old intrinsics of WebAssembly.
; What is only looked for in bitcode: llvm-as leaves it as it is, and a reader has to upgrade it.

declare ptr @objc_retain(ptr)
declare void @objc_release(ptr)
declare void @objc_storeStrong(ptr, ptr)
declare ptr @objc_autoreleasePoolPush()
declare i32 @objc_sync_enter(ptr)
declare ptr @objc_autoreleaseReturnValue(ptr)
; The result has another type than that of the intrinsic.
declare i64 @objc_retainBlock(ptr)
declare void @clang.arc.use(...)

define ptr @arc(ptr %a, ptr %b) {
  %kept = tail call ptr @objc_retain(ptr %a)
  %pool = call ptr @objc_autoreleasePoolPush()
  call void @objc_storeStrong(ptr %a, ptr %b)
  %lock = call i32 @objc_sync_enter(ptr %a)
  %block = call i64 @objc_retainBlock(ptr %a)
  call void (...) @clang.arc.use(ptr %a, i32 %lock)
  notail call void @objc_release(ptr %b)
  %r = tail call ptr @objc_autoreleaseReturnValue(ptr %kept)
  ret ptr %r
}

define ptr @not_only_called() {
  ret ptr @objc_release
}

define void @marker() {
  call void asm sideeffect "mov\09fp, fp\09\09# marker for objc_retainAutoreleaseReturnValue", ""()
  call void asm sideeffect "nop # marker for objc_retainAutoreleaseReturnValue", ""()
  ret void
}

define void @loop(i1 %c) {
entry:
  br label %body
body:
  br i1 %c, label %body, label %exit, !llvm.loop !1
exit:
  br i1 %c, label %body, label %end, !llvm.loop !5
end:
  ret void
}

define float @atomics(ptr %p, float %v, i32 %i) "amdgpu-unsafe-fp-atomics"="true" {
  %a = atomicrmw fadd ptr %p, float %v seq_cst
  %b = atomicrmw fmax ptr %p, float %v monotonic
  %c = atomicrmw add ptr %p, i32 %i seq_cst
  ret float %a
}

define float @safe_atomics(ptr %p, float %v) "amdgpu-unsafe-fp-atomics"="false" {
  %a = atomicrmw fadd ptr %p, float %v seq_cst
  ret float %a
}

declare void @declared() "amdgpu-unsafe-fp-atomics"="true"

!clang.arc.retainAutoreleasedReturnValueMarker = !{!0}
!0 = !{!"mov\09fp, fp\09\09# marker for objc_retainAutoreleaseReturnValue"}
!1 = distinct !{!1, !2, !3, !4}
!2 = !{!"llvm.vectorizer.width", i32 4}
!3 = !{!"llvm.vectorizer.unroll", i32 2}
!4 = !{!"llvm.loop.unroll.disable"}
!5 = distinct !{!5, !4}
