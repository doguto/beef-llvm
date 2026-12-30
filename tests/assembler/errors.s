# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# llvm-mc has to report errors for the same lines.
	.text
	foo %eax
	add (%rax)
	addl %rax, %eax
	add $1, (%rax)
	inc
	movq %rax, %r99
	mov %rip, %rax
	mov (%rax,%rsp), %ecx
	mov (%rax,%ecx), %ecx
	mov (%ax), %ecx
	mov (%rax,%rcx,3), %ecx
	mov 0x123456789(%rax), %ecx
	mov %eax:4, %ecx
	mov $%eax, %ecx
	mov (4, %eax
	mov %eax %ecx
	mov %ah, %r8b
	mov %ah, %sil
	pusha
	{vex} addps %xmm1, %xmm2
	{foo} nop
	{evex nop
	vaddps {rq-sae}, %zmm1, %zmm2, %zmm3
	vaddps (%rax){1to3}, %zmm1, %zmm2
	vaddps %zmm1, %zmm2, %zmm3{%k0}
	vaddps %zmm1, %zmm2, %zmm3{%eax}
	vpermil2ps $16, %xmm1, %xmm2, %xmm3, %xmm4
	tdpbssd %tmm1, %tmm1, %tmm3
	fadd %st(8)
	movsb (%rsi), (%edi)
	int $300
	ccmpe {dfv=cf,cf} %rax, %rbx
	data32 nop
label:
label:
	label = 3
	.set
	.set x y
	x = 1 +
	.equiv twice, 1
	.equiv twice, 2
	.byte 256
	.byte 1 2
	.long foo@NOSUCH
	.ascii 5
	.ascii "\q"
	.float abc
	.p2align 40
	.balign 3
	.section
	.section .a,"q"
	.section .b,"aM",@progbits
	.section .c,"a",@nosuchtype
	.section .d,"aG",@progbits
	.type label, @nosuch
	.size label
	.comm label, 4
	.comm
	.popsection
	.nosuchdirective 1, 2
	.elseif 1
	.else
	.endif
	.endm
	.endr
	.purgem nosuch
	.error "message"
	.err
	.if foo
	.endif
	.cfi_endproc
	.cfi_def_cfa_offset 8
	.jmp:
	jmp 5b
	.space foo
	.org foo + bar
	.att_syntax noprefix
	.rept -1
	.macro m a, a
	.macro n a:nosuch
	`
	.lcomm a, 4, 4
	.section .sun,#alloc
	jmp *(%rax
	1:
	1 nop
	.quad 0x123456789012345678901234567890123456789012
	.quad 09
	.quad 0b
	.quad 'ab'
	.ascii "abc
