; Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
; under the Apache License v2.0 with LLVM Exceptions.
; See LICENSE for license information.
; SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
; Without an option the module decides about the code model.
@data = internal global [100000 x i8] zeroinitializer

define ptr @address() {
  ret ptr @data
}

declare void @callee()

define void @call() {
  call void @callee()
  ret void
}

!llvm.module.flags = !{!0}
!0 = !{i32 1, !"Code Model", i32 4}
