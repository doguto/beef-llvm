# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
	.text
	.globl	f
	.type f,@function
f:
	.cfi_startproc
	pushq %rbp
	.cfi_def_cfa_offset 16
	.cfi_offset %rbp, -16
	movq %rsp, %rbp
1:	add $1, %eax
	jmp 1b
	addl $300, 8(%rdi,%rsi,4)
	lock; incl (%rax)
	lock incl (%rax)
	rep movsb
	call g@PLT
	movq x@GOTPCREL(%rip), %rax
	vpaddd (%rax){1to16}, %zmm1, %zmm2{%k1}{z}
	vcmpltps %xmm1, %xmm2, %xmm3
	fsub
	shl $1, %eax
	int $3
	retq
	.cfi_endproc
	.size f, .-f
	.macro foo a, b=3
	.long \a
	.quad \b
	.endm
	.data
	foo 1
	foo 2, x-4
	.irp i, 1,2,3
	.byte \i
	.endr
	.rept 2
	.asciz "h\n\101"
	.endr
	.if 1 > 2
	.byte 9
	.else
	.byte 8
	.endif
	.section .note.GNU-stack,"",@progbits
