# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Padding that keeps branches from crossing or ending at a boundary.
# options: -x86-align-branch-boundary=32 -x86-align-branch=fused+jcc
# options: -x86-align-branch-boundary=32 -x86-align-branch=jmp
# options: -x86-align-branch-boundary=32 -x86-align-branch=call
# options: -x86-align-branch-boundary=32 -x86-align-branch=ret
# options: -x86-align-branch-boundary=32 -x86-align-branch=indirect
# options: -x86-align-branch-boundary=32 -x86-align-branch=fused+jcc+jmp+call+ret+indirect
# options: -x86-align-branch-boundary=64 -x86-align-branch=fused+jcc
# options: -x86-align-branch-boundary=64 -x86-align-branch=jmp
# options: -x86-align-branch-boundary=64 -x86-align-branch=call
# options: -x86-align-branch-boundary=64 -x86-align-branch=ret
# options: -x86-align-branch-boundary=64 -x86-align-branch=indirect
# options: -x86-align-branch-boundary=64 -x86-align-branch=fused+jcc+jmp+call+ret+indirect
# options: -x86-branches-within-32B-boundaries
# options: -x86-branches-within-32B-boundaries -x86-pad-max-prefix-size=5
# options: -x86-branches-within-32B-boundaries -x86-pad-max-prefix-size=2 -x86-pad-for-align
# options: -x86-branches-within-32B-boundaries -x86-pad-max-prefix-size=4 -x86-pad-for-branch-align=false
# options: -x86-pad-for-align -x86-pad-max-prefix-size=15
# options: -x86-pad-for-align
# options: -mc-relax-all
# options: -mc-relax-all -x86-branches-within-32B-boundaries -x86-pad-max-prefix-size=5
	.text
.L0:
	vaddps %ymm1, %ymm2, %ymm3
	xorl %eax, %eax
	sti
	pushq $2
	callq *8(%rbp)
	call foo
	subq $8, %rsp
	jne .L0
	movl 8(%rbp), %ecx
	.nops 20, 3
	leaq 64(%rsp,%rax,4), %rdx
	pushq %rbp
	cmpl foo(%rip), %eax
	jo .L8
.L1:
	movabsq $1234567890123, %rax
	movl %eax, %fs:0x1
	addl $5, %eax
	call foo
	pushq %rbp
	incl %ecx
	jb .L0
	lock
	callq *8(%rbp)
	movabsq $1234567890123, %rax
	decq %rdx
	js .L9
.L2:
	movabsq $1234567890123, %rax
	addl $5, %eax
	vaddps %ymm1, %ymm2, %ymm3
	cmpl %eax, %ecx
	jg .L1
	movl %eax, %fs:0x1
	lock
	jmpq *%rax
	movabsq $1234567890123, %rax
	.p2align 4
	jmp .L4
	pushq %rbp
	xorl %eax, %eax
	jmp .L3
.L3:
	.byte 0x66
	sti
	movw %ax, %ss
	.nops 20, 3
	addl %ecx, %eax
	jb .L2
	jmpq *%rax
	.p2align 5, 0x90
	sti
	subq $8, %rsp
	xorl %eax, %eax
	jo .L0
	lock
	movq %rsp, %rbp
	jmp .L5
.L4:
	rep
	call foo
	vaddps %ymm1, %ymm2, %ymm3
	pushq $2
	andl $3, %eax
	jo .L0
	cmpl foo(%rip), %eax
	jb .L12
	callq *8(%rbp)
.L5:
	movq %rsp, %rbp
	leaq 64(%rsp,%rax,4), %rdx
	xorl %eax, %eax
	cmpl foo(%rip), %eax
	jne .L0
	movq %rsp, %rbp
	subq $8, %rsp
	jb .L13
	xorl %eax, %eax
	call *foo@GOTPCREL(%rip)
	movl 8(%rbp), %ecx
	movabsq $1234567890123, %rax
	.byte 0x66
	decq %rdx
	jne .L6
.L6:
	movabsq $1234567890123, %rax
	.p2align 5, 0x90
	.long 7
	.p2align 4
	jmpq *%rax
	lock
	.p2align 4
	jmp .L8
	.nops 7
	movabsq $1234567890123, %rax
	movsb %fs:(%rsi), (%rdi)
	call foo
	andl $3, %eax
	sti
	jg .L8
.L7:
	addq foo@GOTPCREL(%rip), %rax
	movq %rsp, %rbp
	lock
	sti
	retq
	vaddps %ymm1, %ymm2, %ymm3
	pushq $2
	pushq $2
	retq
	.nops 20, 3
	cmpl foo(%rip), %eax
	js .L6
	lock
	.p2align 5, 0x90
	movsb %fs:(%rsi), (%rdi)
	retq
.L8:
	movsb %fs:(%rsi), (%rdi)
	sti
	jmpq *%rax
	movabsq $1234567890123, %rax
	pushq $2
	retq
	addl $5, %eax
	.p2align 5, 0x90
	movabsq $1234567890123, %rax
	nop
	jmpq *%rax
	pushq $2
	movl %eax, %fs:0x1
	jmpq *%rax
.L9:
	.fill 3, 1, 0x90
	decq %rdx
	ja .L3
	xorl %eax, %eax
	pushq %rbp
	subq $8, %rsp
	jb .L9
	addq foo@GOTPCREL(%rip), %rax
	jmp .L9
	leaq 64(%rsp,%rax,4), %rdx
	movabsq $1234567890123, %rax
	movq %rsp, %rbp
	addl %ecx, %eax
	ja .L9
.L10:
	decq %rdx
	je .L12
	nop
	leaq 64(%rsp,%rax,4), %rdx
	pushq $2
	sti
	cmpl foo(%rip), %eax
	jo .L9
	retq
	jmp .L4
.L11:
	.nops 7
	.p2align 5, 0x90
	retq
	addl $5, %eax
	.byte 0x66
	call *foo@GOTPCREL(%rip)
	sti
	.long 7
	addl $5, %eax
	movabsq $1234567890123, %rax
	subq $8, %rsp
	jb .L5
	movl %eax, %fs:0x1
	sti
	addq foo@GOTPCREL(%rip), %rax
	pushq %rbp
	addl %ecx, %eax
	ja .L13
.L12:
	.byte 0x66
	.byte 0x66
	leaq 64(%rsp,%rax,4), %rdx
	decq %rdx
	jo .L14
	.fill 3, 1, 0x90
	cmpl foo(%rip), %eax
	jne .L6
	retq
	lock
	addl $5, %eax
	.p2align 4
	subq $8, %rsp
	je .L11
.L13:
	movw %ax, %ss
	cmpl foo(%rip), %eax
	jne .L12
	addl %ecx, %eax
	js .L13
	.p2align 4
	.fill 3, 1, 0x90
	testq %rax, %rax
	addl $5, %eax
	js .L15
	.nops 7
	pushq $2
	call *foo@GOTPCREL(%rip)
.L14:
	pushq %rbp
	.long 7
	sti
	sti
	callq *8(%rbp)
	movq %rsp, %rbp
	subq $8, %rsp
	je .L13
	nop
	pushq %rbp
	.byte 0x66
	.byte 0x66
	call *foo@GOTPCREL(%rip)
	movw %ax, %ss
	.p2align 4
	movw %ax, %ss
	call foo
.L15:
	.long 7
	movl %eax, %fs:0x1
	call *foo@GOTPCREL(%rip)
	.nops 20, 3
	lock
	movsb %fs:(%rsi), (%rdi)
	call foo
	.p2align 4
	subq $8, %rsp
	ja .L23
	.byte 0x66
	cmpl %eax, %ecx
	leaq 64(%rsp,%rax,4), %rdx
	js .L9
.L16:
	jmp .L15
	xorl %eax, %eax
	.byte 0x66
	call *foo@GOTPCREL(%rip)
	movq %rsp, %rbp
	movl 8(%rbp), %ecx
	movl 8(%rbp), %ecx
	jmp foo@PLT
	retq
.L17:
	addl $5, %eax
	movabsq $1234567890123, %rax
	.fill 3, 1, 0x90
	addl %ecx, %eax
	nop
	je .L17
	movl 8(%rbp), %ecx
	addq foo@GOTPCREL(%rip), %rax
	movw %ax, %ss
	xorl %eax, %eax
	testq %rax, %rax
	ja .L16
	pushq %rbp
	subq $8, %rsp
	jg .L19
	movq %rsp, %rbp
	addl $5, %eax
	cmpl foo(%rip), %eax
	ja .L25
.L18:
	.fill 3, 1, 0x90
	leaq 64(%rsp,%rax,4), %rdx
	vaddps %ymm1, %ymm2, %ymm3
	movl %eax, %fs:0x1
	cmpl foo(%rip), %eax
	jb .L12
	sti
	call foo
	pushq $2
	jmp .L17
	addq foo@GOTPCREL(%rip), %rax
	movq %rsp, %rbp
	movl %eax, %fs:0x1
	movl 8(%rbp), %ecx
	call foo
.L19:
	.long 7
	.p2align 4
	rep
	jmp .L18
	xorl %eax, %eax
	movw %ax, %ss
	movq %rsp, %rbp
	addl $5, %eax
	call foo
	call *foo@GOTPCREL(%rip)
	nop
	addl $5, %eax
	pushq $2
	incl %ecx
	ja .L13
.L20:
	movw %ax, %ss
	movw %ax, %ss
	retq
	movsb %fs:(%rsi), (%rdi)
	.byte 0x66
	incl %ecx
	jne .L21
	addl %ecx, %eax
	je .L19
	.p2align 4
	addq foo@GOTPCREL(%rip), %rax
	sti
	cmpl foo(%rip), %eax
	ja .L19
.L21:
	rep
	.long 7
	.long 7
	addl %ecx, %eax
	movw %ax, %ss
	jo .L20
	addl $5, %eax
	.nops 7
	vaddps %ymm1, %ymm2, %ymm3
	addl %ecx, %eax
	jg .L20
	movq %rsp, %rbp
	retq
	rep
	movq %rsp, %rbp
	subq $8, %rsp
	jb .L29
.L22:
	subq $8, %rsp
	jg .L30
	movq %rsp, %rbp
	callq *8(%rbp)
	addq foo@GOTPCREL(%rip), %rax
	call *foo@GOTPCREL(%rip)
	addq foo@GOTPCREL(%rip), %rax
	lock
	cmpl foo(%rip), %eax
	pushq $2
	jne .L22
.L23:
	leaq 64(%rsp,%rax,4), %rdx
	jmp .L23
	.byte 0x66
	xorl %eax, %eax
	vaddps %ymm1, %ymm2, %ymm3
	pushq %rbp
	decq %rdx
	je .L25
	.p2align 5, 0x90
	.nops 20, 3
	sti
	movl 8(%rbp), %ecx
	subq $8, %rsp
	.p2align 4
	je .L31
	movsb %fs:(%rsi), (%rdi)
	cmpl %eax, %ecx
	.byte 0x66
	jne .L22
.L24:
	movsb %fs:(%rsi), (%rdi)
	movq %rsp, %rbp
	call foo
	pushq $2
	call foo
	leaq 64(%rsp,%rax,4), %rdx
	movl %eax, %fs:0x1
	rep
	movl 8(%rbp), %ecx
	addl %ecx, %eax
	jo .L23
	.fill 3, 1, 0x90
	andl $3, %eax
	ja .L23
.L25:
	.p2align 5, 0x90
	movsb %fs:(%rsi), (%rdi)
	addl $5, %eax
	cmpl foo(%rip), %eax
	jo .L33
	.nops 7
	subq $8, %rsp
	vaddps %ymm1, %ymm2, %ymm3
	jo .L24
	rep
	addl $5, %eax
	addl $5, %eax
	incl %ecx
	jo .L19
	.nops 20, 3
	addq foo@GOTPCREL(%rip), %rax
	leaq 64(%rsp,%rax,4), %rdx
	incl %ecx
	nop
	jo .L26
.L26:
	sti
	movl 8(%rbp), %ecx
	andl $3, %eax
	jo .L25
	pushq %rbp
	lock
	movsb %fs:(%rsi), (%rdi)
	addl $5, %eax
	addl %ecx, %eax
	jg .L20
	decq %rdx
	jo .L34
	.nops 7
	addl $5, %eax
	rep
	addl %ecx, %eax
	jg .L25
.L27:
	lock
	movq %rsp, %rbp
	cmpl %eax, %ecx
	movq %rsp, %rbp
	jb .L26
	.byte 0x66
	vaddps %ymm1, %ymm2, %ymm3
	decq %rdx
	nop
	js .L21
	pushq %rbp
	movabsq $1234567890123, %rax
	call foo
	addl %ecx, %eax
	jb .L28
.L28:
	.byte 0x66
	.byte 0x66
	movl 8(%rbp), %ecx
	incl %ecx
	jne .L29
	.long 7
	call foo
	.p2align 4
	.p2align 4
	.fill 3, 1, 0x90
	pushq %rbp
	decq %rdx
	jb .L27
	call foo
.L29:
	pushq $2
	sti
	movw %ax, %ss
	cmpl foo(%rip), %eax
	js .L31
	.p2align 5, 0x90
	sti
	leaq 64(%rsp,%rax,4), %rdx
	sti
	jmp foo@PLT
	andl $3, %eax
	leaq 64(%rsp,%rax,4), %rdx
	jne .L23
	movq %rsp, %rbp
	movl 8(%rbp), %ecx
	movabsq $1234567890123, %rax
	cmpl foo(%rip), %eax
	jb .L31
.L30:
	.p2align 4
	addq foo@GOTPCREL(%rip), %rax
	callq *8(%rbp)
	cmpl %eax, %ecx
	.fill 3, 1, 0x90
	ja .L30
	movabsq $1234567890123, %rax
	movw %ax, %ss
	pushq %rbp
	rep
	cmpl foo(%rip), %eax
	ja .L38
	.nops 7
	pushq $2
	pushq $2
	cmpl %eax, %ecx
	jo .L32
.L31:
	sti
	.nops 20, 3
	pushq %rbp
	call foo
	lock
	movl %eax, %fs:0x1
	andl $3, %eax
	jo .L30
	lock
	pushq %rbp
	vaddps %ymm1, %ymm2, %ymm3
	cmpl %eax, %ecx
	jg .L39
	sti
	pushq $2
	callq *8(%rbp)
.L32:
	.p2align 4
	testq %rax, %rax
	jo .L26
	.byte 0x66
	movw %ax, %ss
	pushq %rbp
	addq foo@GOTPCREL(%rip), %rax
	incl %ecx
	ja .L34
	movw %ax, %ss
	rep
	callq *8(%rbp)
	leaq 64(%rsp,%rax,4), %rdx
	movl 8(%rbp), %ecx
	cmpl foo(%rip), %eax
	je .L32
.L33:
	movl %eax, %fs:0x1
	addl %ecx, %eax
	je .L41
	.nops 20, 3
	movsb %fs:(%rsi), (%rdi)
	movsb %fs:(%rsi), (%rdi)
	.nops 7
	incl %ecx
	ja .L41
	leaq 64(%rsp,%rax,4), %rdx
	lock
	.byte 0x66
	vaddps %ymm1, %ymm2, %ymm3
	retq
	.byte 0x66
	cmpl foo(%rip), %eax
	ja .L32
.L34:
	movabsq $1234567890123, %rax
	.byte 0x66
	nop
	rep
	andl $3, %eax
	je .L28
	addl $5, %eax
	.p2align 5, 0x90
	movl %eax, %fs:0x1
	subq $8, %rsp
	jb .L35
	.p2align 4
	movl 8(%rbp), %ecx
	pushq %rbp
	nop
	testq %rax, %rax
	js .L42
	movl 8(%rbp), %ecx
	.nops 20, 3
	.long 7
	xorl %eax, %eax
	jmp foo@PLT
.L35:
	pushq $2
	call *foo@GOTPCREL(%rip)
	testq %rax, %rax
	js .L36
	movabsq $1234567890123, %rax
	.long 7
	jmp foo@PLT
	subq $8, %rsp
	je .L35
.L36:
	sti
	addl $5, %eax
	addq foo@GOTPCREL(%rip), %rax
	pushq %rbp
	andl $3, %eax
	je .L38
	xorl %eax, %eax
	pushq $2
	lock
	subq $8, %rsp
	jo .L35
	rep
	subq $8, %rsp
	jo .L38
	decq %rdx
	jo .L30
.L37:
	incl %ecx
	jb .L31
	addq foo@GOTPCREL(%rip), %rax
	xorl %eax, %eax
	testq %rax, %rax
	jne .L36
	.nops 7
	call foo
	testq %rax, %rax
	addl $5, %eax
	js .L39
.L38:
	subq $8, %rsp
	jo .L37
	movl %eax, %fs:0x1
	movq %rsp, %rbp
	nop
	nop
	testq %rax, %rax
	ja .L40
	.p2align 5, 0x90
	pushq %rbp
	movq %rsp, %rbp
	decq %rdx
	jg .L38
	movsb %fs:(%rsi), (%rdi)
	.nops 20, 3
	movq %rsp, %rbp
	nop
	decq %rdx
	jo .L37
.L39:
	movw %ax, %ss
	pushq %rbp
	movabsq $1234567890123, %rax
	incl %ecx
	je .L40
	nop
	movw %ax, %ss
	addl %ecx, %eax
	js .L41
	jmp foo@PLT
	.long 7
	decq %rdx
	.byte 0x66
	jb .L38
.L40:
	movsb %fs:(%rsi), (%rdi)
	jmpq *%rax
	.fill 3, 1, 0x90
	.long 7
	testq %rax, %rax
	ja .L40
	decq %rdx
	addl $5, %eax
	jo .L39
	rep
	nop
	testq %rax, %rax
	je .L40
.L41:
	sti
	lock
	sti
	subq $8, %rsp
	jb .L43
	addl $5, %eax
	vaddps %ymm1, %ymm2, %ymm3
	pushq %rbp
	.nops 7
	call foo
	.p2align 4
	jmp .L49
	incl %ecx
	je .L41
.L42:
	leaq 64(%rsp,%rax,4), %rdx
	movq %rsp, %rbp
	pushq $2
	movw %ax, %ss
	callq *8(%rbp)
	.long 7
	.long 7
	retq
	.p2align 5, 0x90
	vaddps %ymm1, %ymm2, %ymm3
	pushq $2
	.nops 20, 3
	jmpq *%rax
	movabsq $1234567890123, %rax
	.nops 20, 3
	subq $8, %rsp
	nop
	ja .L50
.L43:
	movw %ax, %ss
	movl 8(%rbp), %ecx
	.p2align 5, 0x90
	lock
	decq %rdx
	sti
	je .L37
	pushq %rbp
	.nops 20, 3
	.nops 20, 3
	jmp .L43
	andl $3, %eax
	js .L51
	vaddps %ymm1, %ymm2, %ymm3
	vaddps %ymm1, %ymm2, %ymm3
	call *foo@GOTPCREL(%rip)
.L44:
	cmpl %eax, %ecx
	jne .L45
	movsb %fs:(%rsi), (%rdi)
	callq *8(%rbp)
	movabsq $1234567890123, %rax
	.fill 3, 1, 0x90
	addl $5, %eax
	andl $3, %eax
	je .L38
	movq %rsp, %rbp
	pushq $2
	.fill 3, 1, 0x90
	call *foo@GOTPCREL(%rip)
.L45:
	jmp .L44
	xorl %eax, %eax
	.p2align 5, 0x90
	.fill 3, 1, 0x90
	call foo
	pushq $2
	movl 8(%rbp), %ecx
	pushq $2
	movl %eax, %fs:0x1
	jmp .L53
	retq
.L46:
	.nops 7
	xorl %eax, %eax
	movl %eax, %fs:0x1
	movsb %fs:(%rsi), (%rdi)
	jmp .L54
	lock
	vaddps %ymm1, %ymm2, %ymm3
	.long 7
	andl $3, %eax
	jne .L47
	movw %ax, %ss
	addl $5, %eax
	movsb %fs:(%rsi), (%rdi)
	retq
	nop
	.long 7
	movl %eax, %fs:0x1
	addl $5, %eax
	call *foo@GOTPCREL(%rip)
.L47:
	.long 7
	.fill 3, 1, 0x90
	.p2align 5, 0x90
	incl %ecx
	.p2align 4
	jb .L55
	.long 7
	.nops 20, 3
	sti
	pushq %rbp
	subq $8, %rsp
	jb .L47
	leaq 64(%rsp,%rax,4), %rdx
	addq foo@GOTPCREL(%rip), %rax
	movabsq $1234567890123, %rax
	.byte 0x66
	jmp foo@PLT
	lock
	.fill 3, 1, 0x90
	decq %rdx
	ja .L46
.L48:
	.p2align 4
	movsb %fs:(%rsi), (%rdi)
	jmp foo@PLT
	retq
	retq
	movabsq $1234567890123, %rax
	movq %rsp, %rbp
	.nops 7
	movw %ax, %ss
	call *foo@GOTPCREL(%rip)
.L49:
	movl 8(%rbp), %ecx
	.byte 0x66
	retq
	jmpq *%rax
	movl %eax, %fs:0x1
	movl %eax, %fs:0x1
	lock
	testq %rax, %rax
	ja .L48
	movl 8(%rbp), %ecx
	.long 7
	.byte 0x66
	cmpl %eax, %ecx
	ja .L48
.L50:
	movsb %fs:(%rsi), (%rdi)
	movl 8(%rbp), %ecx
	andl $3, %eax
	jne .L58
	movl 8(%rbp), %ecx
	movabsq $1234567890123, %rax
	leaq 64(%rsp,%rax,4), %rdx
	jmp .L49
	callq *8(%rbp)
	.byte 0x66
	movl 8(%rbp), %ecx
	vaddps %ymm1, %ymm2, %ymm3
	jmp foo@PLT
.L51:
	movq %rsp, %rbp
	nop
	.p2align 5, 0x90
	addl %ecx, %eax
	js .L51
	movl %eax, %fs:0x1
	addl $5, %eax
	lock
	movq %rsp, %rbp
	subq $8, %rsp
	jo .L59
	movsb %fs:(%rsi), (%rdi)
	.p2align 5, 0x90
	vaddps %ymm1, %ymm2, %ymm3
	lock
	retq
	.p2align 4
	movw %ax, %ss
	pushq $2
	incl %ecx
	jg .L45
.L52:
	call foo
	movabsq $1234567890123, %rax
	subq $8, %rsp
	jne .L60
	pushq $2
	cmpl foo(%rip), %eax
	jg .L54
	jmp .L46
.L53:
	pushq %rbp
	jmpq *%rax
	.p2align 5, 0x90
	.fill 3, 1, 0x90
	lock
	cmpl foo(%rip), %eax
	.byte 0x66
	js .L47
	sti
	addl $5, %eax
	lock
	cmpl %eax, %ecx
	movabsq $1234567890123, %rax
	js .L61
	addq foo@GOTPCREL(%rip), %rax
	lock
	.byte 0x66
	retq
.L54:
	.p2align 5, 0x90
	rep
	pushq $2
	pushq $2
	jmp .L48
	.nops 20, 3
	callq *8(%rbp)
	.long 7
	sti
	movq %rsp, %rbp
	subq $8, %rsp
	jg .L54
	movabsq $1234567890123, %rax
	call foo
.L55:
	movsb %fs:(%rsi), (%rdi)
	movl 8(%rbp), %ecx
	movw %ax, %ss
	call foo
	pushq %rbp
	nop
	testq %rax, %rax
	ja .L63
	.byte 0x66
	.nops 20, 3
	testq %rax, %rax
	ja .L56
	.long 7
	addq foo@GOTPCREL(%rip), %rax
	xorl %eax, %eax
	movq %rsp, %rbp
	cmpl %eax, %ecx
	movq %rsp, %rbp
	jne .L56
.L56:
	jmp .L56
	.long 7
	jmpq *%rax
	lock
	.p2align 5, 0x90
	movl %eax, %fs:0x1
	call *foo@GOTPCREL(%rip)
	.fill 3, 1, 0x90
	.long 7
	.fill 3, 1, 0x90
	.fill 3, 1, 0x90
	jmp foo@PLT
.L57:
	nop
	pushq %rbp
	movsb %fs:(%rsi), (%rdi)
	.long 7
	testq %rax, %rax
	jb .L51
	testq %rax, %rax
	jne .L51
	cmpl foo(%rip), %eax
	jo .L56
	movw %ax, %ss
	movabsq $1234567890123, %rax
	movl 8(%rbp), %ecx
	call foo
.L58:
	movw %ax, %ss
	cmpl %eax, %ecx
	ja .L60
	pushq $2
	call *foo@GOTPCREL(%rip)
	movl %eax, %fs:0x1
	leaq 64(%rsp,%rax,4), %rdx
	jmpq *%rax
	pushq $2
	xorl %eax, %eax
	.long 7
	xorl %eax, %eax
	cmpl foo(%rip), %eax
	jo .L58
.L59:
	jmp foo@PLT
	sti
	decq %rdx
	jb .L67
	movabsq $1234567890123, %rax
	pushq %rbp
	decq %rdx
	jg .L53
	andl $3, %eax
	je .L67
.L60:
	addl $5, %eax
	sti
	pushq %rbp
	retq
	vaddps %ymm1, %ymm2, %ymm3
	.nops 20, 3
	.long 7
	callq *8(%rbp)
	movabsq $1234567890123, %rax
	movw %ax, %ss
	.byte 0x66
	cmpl %eax, %ecx
	js .L54
	subq $8, %rsp
	jg .L54
.L61:
	rep
	movl 8(%rbp), %ecx
	movl %eax, %fs:0x1
	xorl %eax, %eax
	andl $3, %eax
	jo .L62
	jmp foo@PLT
	jmp foo@PLT
	subq $8, %rsp
	js .L60
.L62:
	.byte 0x66
	callq *8(%rbp)
	cmpl foo(%rip), %eax
	ja .L70
	movl %eax, %fs:0x1
	movw %ax, %ss
	addl %ecx, %eax
	jne .L63
	retq
.L63:
	subq $8, %rsp
	jg .L65
	pushq $2
	movq %rsp, %rbp
	.fill 3, 1, 0x90
	retq
	.long 7
	.p2align 5, 0x90
	testq %rax, %rax
	ja .L57
	.byte 0x66
	addq foo@GOTPCREL(%rip), %rax
	nop
	jmpq *%rax
.L64:
	andl $3, %eax
	js .L64
	.byte 0x66
	.fill 3, 1, 0x90
	cmpl %eax, %ecx
	jg .L58
	movq %rsp, %rbp
	.nops 20, 3
	call *foo@GOTPCREL(%rip)
	retq
.L65:
	lock
	.byte 0x66
	decq %rdx
	jb .L73
	.p2align 5, 0x90
	pushq $2
	jmpq *%rax
	.fill 3, 1, 0x90
	.long 7
	movq %rsp, %rbp
	andl $3, %eax
	je .L65
	retq
.L66:
	movsb %fs:(%rsi), (%rdi)
	movl 8(%rbp), %ecx
	subq $8, %rsp
	jb .L68
	xorl %eax, %eax
	andl $3, %eax
	jb .L74
	pushq %rbp
	addq foo@GOTPCREL(%rip), %rax
	movw %ax, %ss
	addl %ecx, %eax
	ja .L67
	.long 7
	movl 8(%rbp), %ecx
	lock
	movw %ax, %ss
	incl %ecx
	jb .L65
.L67:
	.nops 20, 3
	addq foo@GOTPCREL(%rip), %rax
	.p2align 5, 0x90
	jmp foo@PLT
	lock
	movl 8(%rbp), %ecx
	rep
	rep
	cmpl %eax, %ecx
	.p2align 4
	je .L61
	.p2align 4
	.p2align 5, 0x90
	incl %ecx
	js .L67
	leaq 64(%rsp,%rax,4), %rdx
	sti
	testq %rax, %rax
	je .L69
.L68:
	movl 8(%rbp), %ecx
	leaq 64(%rsp,%rax,4), %rdx
	jmp foo@PLT
	sti
	rep
	vaddps %ymm1, %ymm2, %ymm3
	.byte 0x66
	retq
	subq $8, %rsp
	jo .L70
	.p2align 4
	leaq 64(%rsp,%rax,4), %rdx
	call *foo@GOTPCREL(%rip)
.L69:
	nop
	movw %ax, %ss
	addq foo@GOTPCREL(%rip), %rax
	.nops 20, 3
	cmpl %eax, %ecx
	je .L68
	addl $5, %eax
	movl 8(%rbp), %ecx
	xorl %eax, %eax
	retq
	leaq 64(%rsp,%rax,4), %rdx
	.fill 3, 1, 0x90
	cmpl %eax, %ecx
	js .L71
	movw %ax, %ss
	sti
	rep
	vaddps %ymm1, %ymm2, %ymm3
	cmpl foo(%rip), %eax
	jg .L77
.L70:
	call foo
	incl %ecx
	jne .L64
	nop
	lock
	xorl %eax, %eax
	addl $5, %eax
	call foo
	call *foo@GOTPCREL(%rip)
.L71:
	.p2align 4
	leaq 64(%rsp,%rax,4), %rdx
	.long 7
	movsb %fs:(%rsi), (%rdi)
	jmp .L72
	movabsq $1234567890123, %rax
	.nops 20, 3
	.long 7
	.nops 7
	andl $3, %eax
	ja .L79
	addl %ecx, %eax
	jg .L72
	movw %ax, %ss
	vaddps %ymm1, %ymm2, %ymm3
	callq *8(%rbp)
.L72:
	addl $5, %eax
	nop
	incl %ecx
	ja .L74
	cmpl %eax, %ecx
	jg .L74
	vaddps %ymm1, %ymm2, %ymm3
	retq
	testq %rax, %rax
	je .L80
.L73:
	leaq 64(%rsp,%rax,4), %rdx
	vaddps %ymm1, %ymm2, %ymm3
	movw %ax, %ss
	.long 7
	decq %rdx
	jb .L74
	addq foo@GOTPCREL(%rip), %rax
	xorl %eax, %eax
	.p2align 4
	decq %rdx
	je .L67
	.p2align 5, 0x90
	addl %ecx, %eax
	ja .L81
	addq foo@GOTPCREL(%rip), %rax
	addq foo@GOTPCREL(%rip), %rax
	movabsq $1234567890123, %rax
	movw %ax, %ss
	jmp foo@PLT
.L74:
	.nops 20, 3
	call *foo@GOTPCREL(%rip)
	call foo
	.p2align 4
	.p2align 4
	.p2align 5, 0x90
	subq $8, %rsp
	jne .L82
	movsb %fs:(%rsi), (%rdi)
	.nops 20, 3
	leaq 64(%rsp,%rax,4), %rdx
	incl %ecx
	je .L74
.L75:
	callq *8(%rbp)
	subq $8, %rsp
	jg .L83
	movl 8(%rbp), %ecx
	jmp .L74
	.long 7
	movabsq $1234567890123, %rax
	movl 8(%rbp), %ecx
	decq %rdx
	jg .L74
.L76:
	movsb %fs:(%rsi), (%rdi)
	rep
	pushq $2
	leaq 64(%rsp,%rax,4), %rdx
	subq $8, %rsp
	ja .L76
	movq %rsp, %rbp
	.nops 20, 3
	cmpl %eax, %ecx
	ja .L77
	vaddps %ymm1, %ymm2, %ymm3
	lock
	call foo
	addq foo@GOTPCREL(%rip), %rax
	movl %eax, %fs:0x1
	.nops 20, 3
	jmpq *%rax
.L77:
	rep
	andl $3, %eax
	js .L79
	cmpl foo(%rip), %eax
	js .L77
	lock
	jmpq *%rax
	movl 8(%rbp), %ecx
	.nops 7
	jmp .L71
.L78:
	addq foo@GOTPCREL(%rip), %rax
	cmpl foo(%rip), %eax
	ja .L77
	rep
	jmp .L79
	movsb %fs:(%rsi), (%rdi)
	.byte 0x66
	movw %ax, %ss
	decq %rdx
	jo .L77
	subq $8, %rsp
	xorl %eax, %eax
	jg .L77
.L79:
	sti
	retq
	cmpl %eax, %ecx
	js .L81
	movl 8(%rbp), %ecx
	lock
	.p2align 5, 0x90
	decq %rdx
	.nops 20, 3
	jb .L78
	.fill 3, 1, 0x90
	movw %ax, %ss
	.p2align 5, 0x90
	nop
	jmpq *%rax
.L80:
	.p2align 5, 0x90
	sti
	nop
	addl $5, %eax
	testq %rax, %rax
	jne .L88
	incl %ecx
	jne .L88
	nop
	leaq 64(%rsp,%rax,4), %rdx
	testq %rax, %rax
	ja .L82
	.nops 7
	lock
	pushq $2
	.byte 0x66
	jmpq *%rax
.L81:
	incl %ecx
	jo .L89
	addl $5, %eax
	nop
	sti
	leaq 64(%rsp,%rax,4), %rdx
	decq %rdx
	jne .L89
	.nops 20, 3
	addl $5, %eax
	.long 7
	jmpq *%rax
	subq $8, %rsp
	js .L83
.L82:
	xorl %eax, %eax
	leaq 64(%rsp,%rax,4), %rdx
	movl %eax, %fs:0x1
	.p2align 5, 0x90
	retq
	addq foo@GOTPCREL(%rip), %rax
	.p2align 5, 0x90
	retq
	movabsq $1234567890123, %rax
	leaq 64(%rsp,%rax,4), %rdx
	andl $3, %eax
	jne .L84
	leaq 64(%rsp,%rax,4), %rdx
	.fill 3, 1, 0x90
	movabsq $1234567890123, %rax
	jmp .L90
.L83:
	movq %rsp, %rbp
	movl 8(%rbp), %ecx
	jmpq *%rax
	.fill 3, 1, 0x90
	.p2align 4
	addq foo@GOTPCREL(%rip), %rax
	xorl %eax, %eax
	incl %ecx
	jne .L82
	andl $3, %eax
	js .L77
	.byte 0x66
	cmpl foo(%rip), %eax
	jb .L84
.L84:
	movq %rsp, %rbp
	testq %rax, %rax
	js .L86
	movl %eax, %fs:0x1
	lock
	callq *8(%rbp)
	addq foo@GOTPCREL(%rip), %rax
	movabsq $1234567890123, %rax
	.p2align 4
	jmpq *%rax
	movsb %fs:(%rsi), (%rdi)
	.fill 3, 1, 0x90
	incl %ecx
	movabsq $1234567890123, %rax
	ja .L78
.L85:
	retq
	pushq %rbp
	pushq %rbp
	jmpq *%rax
	addl %ecx, %eax
	jg .L93
	lock
	pushq $2
	call *foo@GOTPCREL(%rip)
.L86:
	addl $5, %eax
	retq
	movw %ax, %ss
	xorl %eax, %eax
	.long 7
	rep
	andl $3, %eax
	lock
	jg .L94
	.p2align 4
	.fill 3, 1, 0x90
	.nops 7
	testq %rax, %rax
	je .L94
	movl 8(%rbp), %ecx
	.fill 3, 1, 0x90
	.byte 0x66
	movsb %fs:(%rsi), (%rdi)
	andl $3, %eax
	jne .L80
.L87:
	movq %rsp, %rbp
	.p2align 4
	.fill 3, 1, 0x90
	cmpl foo(%rip), %eax
	.p2align 5, 0x90
	jo .L88
	nop
	.nops 20, 3
	.nops 20, 3
	pushq $2
	testq %rax, %rax
	jb .L86
	xorl %eax, %eax
	leaq 64(%rsp,%rax,4), %rdx
	movq %rsp, %rbp
	movw %ax, %ss
	testq %rax, %rax
	jg .L86
	pushq $2
	movl %eax, %fs:0x1
	vaddps %ymm1, %ymm2, %ymm3
	incl %ecx
	jg .L95
.L88:
	.nops 20, 3
	callq *8(%rbp)
	.p2align 4
	lock
	movl 8(%rbp), %ecx
	leaq 64(%rsp,%rax,4), %rdx
	andl $3, %eax
	ja .L88
	pushq %rbp
	movsb %fs:(%rsi), (%rdi)
	addl $5, %eax
	call *foo@GOTPCREL(%rip)
	addl $5, %eax
	addq foo@GOTPCREL(%rip), %rax
	cmpl %eax, %ecx
	js .L87
.L89:
	addq foo@GOTPCREL(%rip), %rax
	.long 7
	movsb %fs:(%rsi), (%rdi)
	.p2align 4
	incl %ecx
	js .L91
	addq foo@GOTPCREL(%rip), %rax
	.byte 0x66
	movl 8(%rbp), %ecx
	cmpl %eax, %ecx
	jo .L97
	.long 7
	addl $5, %eax
	rep
	rep
	jmpq *%rax
	testq %rax, %rax
	addq foo@GOTPCREL(%rip), %rax
	je .L90
.L90:
	call foo
	jmpq *%rax
	sti
	movw %ax, %ss
	leaq 64(%rsp,%rax,4), %rdx
	incl %ecx
	addq foo@GOTPCREL(%rip), %rax
	jg .L84
	vaddps %ymm1, %ymm2, %ymm3
	movq %rsp, %rbp
	decq %rdx
	ja .L98
.L91:
	addl $5, %eax
	.nops 20, 3
	incl %ecx
	jb .L85
	jmp foo@PLT
	.p2align 4
	.p2align 4
	testq %rax, %rax
	js .L93
	.nops 20, 3
	testq %rax, %rax
	ja .L85
.L92:
	movl 8(%rbp), %ecx
	movl 8(%rbp), %ecx
	jmp foo@PLT
	callq *8(%rbp)
	pushq %rbp
	pushq $2
	leaq 64(%rsp,%rax,4), %rdx
	cmpl %eax, %ecx
	jg .L94
	.p2align 4
	andl $3, %eax
	ja .L93
.L93:
	.nops 20, 3
	nop
	leaq 64(%rsp,%rax,4), %rdx
	call foo
	movl 8(%rbp), %ecx
	call *foo@GOTPCREL(%rip)
	pushq %rbp
	addq foo@GOTPCREL(%rip), %rax
	vaddps %ymm1, %ymm2, %ymm3
	cmpl %eax, %ecx
	ja .L87
	addl $5, %eax
	addl $5, %eax
	movw %ax, %ss
	testq %rax, %rax
	js .L94
.L94:
	sti
	call *foo@GOTPCREL(%rip)
	movabsq $1234567890123, %rax
	.byte 0x66
	incl %ecx
	je .L102
	addq foo@GOTPCREL(%rip), %rax
	cmpl foo(%rip), %eax
	je .L88
	movl %eax, %fs:0x1
	movl 8(%rbp), %ecx
	.p2align 5, 0x90
	andl $3, %eax
	jo .L94
.L95:
	leaq 64(%rsp,%rax,4), %rdx
	addq foo@GOTPCREL(%rip), %rax
	.p2align 4
	addl %ecx, %eax
	jo .L95
	movsb %fs:(%rsi), (%rdi)
	nop
	jmp .L103
	incl %ecx
	ja .L96
	andl $3, %eax
	jg .L103
.L96:
	movl 8(%rbp), %ecx
	rep
	.long 7
	pushq $2
	testq %rax, %rax
	js .L98
	.p2align 4
	nop
	.byte 0x66
	vaddps %ymm1, %ymm2, %ymm3
	retq
	.byte 0x66
	sti
	call foo
	retq
.L97:
	xorl %eax, %eax
	addl %ecx, %eax
	je .L96
	.nops 7
	retq
	xorl %eax, %eax
	vaddps %ymm1, %ymm2, %ymm3
	movsb %fs:(%rsi), (%rdi)
	.byte 0x66
	decq %rdx
	jne .L96
	leaq 64(%rsp,%rax,4), %rdx
	movsb %fs:(%rsi), (%rdi)
	movl %eax, %fs:0x1
	andl $3, %eax
	jb .L97
.L98:
	leaq 64(%rsp,%rax,4), %rdx
	vaddps %ymm1, %ymm2, %ymm3
	movw %ax, %ss
	movabsq $1234567890123, %rax
	decq %rdx
	js .L100
	movl %eax, %fs:0x1
	.p2align 5, 0x90
	decq %rdx
	jg .L99
	.fill 3, 1, 0x90
	.fill 3, 1, 0x90
	movw %ax, %ss
	movl 8(%rbp), %ecx
	retq
	pushq %rbp
	callq *8(%rbp)
.L99:
	pushq %rbp
	testq %rax, %rax
	js .L101
	leaq 64(%rsp,%rax,4), %rdx
	cmpl %eax, %ecx
	jne .L107
	retq
	sti
	.nops 7
	addl $5, %eax
	.nops 7
	incl %ecx
	jb .L107
.L100:
	vaddps %ymm1, %ymm2, %ymm3
	subq $8, %rsp
	jb .L102
	.p2align 5, 0x90
	movq %rsp, %rbp
	addl $5, %eax
	retq
	nop
	pushq %rbp
	lock
	nop
	callq *8(%rbp)
	.fill 3, 1, 0x90
	addq foo@GOTPCREL(%rip), %rax
	pushq %rbp
	addl $5, %eax
	addl %ecx, %eax
	jg .L108
.L101:
	rep
	movsb %fs:(%rsi), (%rdi)
	movabsq $1234567890123, %rax
	incl %ecx
	jg .L100
	nop
	movsb %fs:(%rsi), (%rdi)
	addq foo@GOTPCREL(%rip), %rax
	testq %rax, %rax
	jg .L102
	pushq $2
	movl %eax, %fs:0x1
	testq %rax, %rax
	jne .L101
	leaq 64(%rsp,%rax,4), %rdx
	leaq 64(%rsp,%rax,4), %rdx
	addq foo@GOTPCREL(%rip), %rax
	subq $8, %rsp
	.long 7
	js .L109
.L102:
	leaq 64(%rsp,%rax,4), %rdx
	.p2align 4
	jmp foo@PLT
	pushq %rbp
	retq
	.fill 3, 1, 0x90
	.nops 20, 3
	decq %rdx
	je .L101
	.nops 7
	.fill 3, 1, 0x90
	movsb %fs:(%rsi), (%rdi)
	.p2align 4
	decq %rdx
	jb .L102
.L103:
	rep
	.nops 20, 3
	call foo
	.p2align 5, 0x90
	addq foo@GOTPCREL(%rip), %rax
	movl %eax, %fs:0x1
	jmpq *%rax
	lock
	addl $5, %eax
	.nops 7
	vaddps %ymm1, %ymm2, %ymm3
	retq
	addq foo@GOTPCREL(%rip), %rax
	.fill 3, 1, 0x90
	cmpl %eax, %ecx
	jo .L97
.L104:
	.nops 20, 3
	lock
	movabsq $1234567890123, %rax
	addl %ecx, %eax
	rep
	jne .L103
	rep
	call foo
	lock
	.p2align 4
	addl $5, %eax
	.p2align 5, 0x90
	call *foo@GOTPCREL(%rip)
	callq *8(%rbp)
.L105:
	.byte 0x66
	addq foo@GOTPCREL(%rip), %rax
	retq
	rep
	addl $5, %eax
	.byte 0x66
	nop
	jmp .L113
	rep
	addl $5, %eax
	.p2align 5, 0x90
	cmpl %eax, %ecx
	js .L106
	movl %eax, %fs:0x1
	pushq %rbp
	movabsq $1234567890123, %rax
	cmpl %eax, %ecx
	.fill 3, 1, 0x90
	jg .L99
.L106:
	.long 7
	.nops 7
	movsb %fs:(%rsi), (%rdi)
	andl $3, %eax
	je .L107
	xorl %eax, %eax
	movl 8(%rbp), %ecx
	andl $3, %eax
	jo .L106
	addl $5, %eax
	call foo
	addl $5, %eax
	xorl %eax, %eax
	decq %rdx
	js .L100
.L107:
	call foo
	lock
	retq
	.nops 20, 3
	call *foo@GOTPCREL(%rip)
	leaq 64(%rsp,%rax,4), %rdx
	jmp foo@PLT
.L108:
	.p2align 4
	.p2align 4
	.p2align 5, 0x90
	pushq $2
	addl %ecx, %eax
	jo .L108
	lock
	.nops 7
	.p2align 5, 0x90
	leaq 64(%rsp,%rax,4), %rdx
	decq %rdx
	je .L109
	.fill 3, 1, 0x90
	subq $8, %rsp
	vaddps %ymm1, %ymm2, %ymm3
	ja .L116
	.p2align 4
	lock
	jmp foo@PLT
.L109:
	incl %ecx
	jne .L117
	nop
	movabsq $1234567890123, %rax
	andl $3, %eax
	jne .L109
	pushq %rbp
	sti
	movabsq $1234567890123, %rax
	call *foo@GOTPCREL(%rip)
	pushq $2
	.fill 3, 1, 0x90
	incl %ecx
	jo .L111
.L110:
	.p2align 5, 0x90
	.nops 20, 3
	pushq %rbp
	.long 7
	testq %rax, %rax
	jb .L111
	addq foo@GOTPCREL(%rip), %rax
	pushq $2
	.nops 7
	nop
	call foo
	nop
	movw %ax, %ss
	.byte 0x66
	subq $8, %rsp
	js .L112
	cmpl foo(%rip), %eax
	ja .L118
.L111:
	andl $3, %eax
	jg .L110
	andl $3, %eax
	js .L110
	movl %eax, %fs:0x1
	incl %ecx
	js .L110
	cmpl %eax, %ecx
	js .L110
.L112:
	lock
	movl 8(%rbp), %ecx
	pushq %rbp
	retq
	cmpl %eax, %ecx
	sti
	jg .L106
	.byte 0x66
	retq
	movl 8(%rbp), %ecx
	.nops 7
	jmp foo@PLT
.L113:
	movabsq $1234567890123, %rax
	addq foo@GOTPCREL(%rip), %rax
	callq *8(%rbp)
	.p2align 5, 0x90
	subq $8, %rsp
	ja .L115
	vaddps %ymm1, %ymm2, %ymm3
	pushq $2
	vaddps %ymm1, %ymm2, %ymm3
	cmpl foo(%rip), %eax
	jb .L107
	nop
	movw %ax, %ss
	cmpl %eax, %ecx
	ja .L113
.L114:
	.p2align 4
	sti
	movsb %fs:(%rsi), (%rdi)
	.long 7
	callq *8(%rbp)
	.nops 20, 3
	pushq $2
	vaddps %ymm1, %ymm2, %ymm3
	jmpq *%rax
	pushq $2
	lock
	sti
	movsb %fs:(%rsi), (%rdi)
	call *foo@GOTPCREL(%rip)
	sti
	pushq %rbp
	movq %rsp, %rbp
	decq %rdx
	jo .L114
.L115:
	lock
	nop
	movl 8(%rbp), %ecx
	addl $5, %eax
	incl %ecx
	jg .L115
	.long 7
	incl %ecx
	jg .L117
	callq *8(%rbp)
	.nops 7
	.p2align 5, 0x90
	pushq $2
	pushq $2
	retq
.L116:
	cmpl %eax, %ecx
	jne .L110
	call *foo@GOTPCREL(%rip)
	pushq $2
	xorl %eax, %eax
	jmp foo@PLT
	movl 8(%rbp), %ecx
	incl %ecx
	jg .L110
.L117:
	movsb %fs:(%rsi), (%rdi)
	xorl %eax, %eax
	movq %rsp, %rbp
	call *foo@GOTPCREL(%rip)
	.p2align 5, 0x90
	leaq 64(%rsp,%rax,4), %rdx
	sti
	cmpl %eax, %ecx
	jo .L116
	andl $3, %eax
	jg .L119
	.nops 20, 3
	call foo
.L118:
	movw %ax, %ss
	decq %rdx
	jne .L112
	.nops 20, 3
	nop
	movsb %fs:(%rsi), (%rdi)
	jmp foo@PLT
	addq foo@GOTPCREL(%rip), %rax
	.p2align 5, 0x90
	.fill 3, 1, 0x90
	jmpq *%rax
	cmpl foo(%rip), %eax
	ja .L118
.L119:
	rep
	addq foo@GOTPCREL(%rip), %rax
	callq *8(%rbp)
	xorl %eax, %eax
	.p2align 4
	movl %eax, %fs:0x1
	addl $5, %eax
	callq *8(%rbp)
	movl 8(%rbp), %ecx
	addl $5, %eax
	cmpl %eax, %ecx
	je .L113
	pushq %rbp
	xorl %eax, %eax
	lock
	cmpl foo(%rip), %eax
	jo .L118
.L120:
	rep
	xorl %eax, %eax
	subq $8, %rsp
	addl $5, %eax
	ja .L122
	lock
	.nops 7
	cmpl %eax, %ecx
	ja .L122
	movl 8(%rbp), %ecx
	sti
	movabsq $1234567890123, %rax
	cmpl foo(%rip), %eax
	jne .L124
	addl %ecx, %eax
	jne .L114
.L121:
	pushq $2
	decq %rdx
	je .L120
	rep
	movl %eax, %fs:0x1
	cmpl %eax, %ecx
	js .L124
	.p2align 5, 0x90
	.byte 0x66
	movl %eax, %fs:0x1
	addl $5, %eax
	incl %ecx
	jg .L121
	.byte 0x66
	movabsq $1234567890123, %rax
	movl %eax, %fs:0x1
	rep
	andl $3, %eax
	pushq %rbp
	js .L122
.L122:
	movl %eax, %fs:0x1
	call foo
	.long 7
	leaq 64(%rsp,%rax,4), %rdx
	subq $8, %rsp
	je .L122
	.nops 7
	addl $5, %eax
	.nops 20, 3
	jmp foo@PLT
	testq %rax, %rax
	jb .L116
.L123:
	lock
	xorl %eax, %eax
	incl %ecx
	jne .L123
	addl $5, %eax
	.nops 7
	andl $3, %eax
	jg .L124
	movabsq $1234567890123, %rax
	incl %ecx
	ja .L117
	incl %ecx
	jne .L122
.L124:
	cmpl %eax, %ecx
	jo .L124
	andl $3, %eax
	je .L124
	cmpl %eax, %ecx
	js .L124
	.nops 7
	pushq $2
	movabsq $1234567890123, %rax
	addq foo@GOTPCREL(%rip), %rax
	addl %ecx, %eax
	jo .L124
	.section .other,"ax",@progbits
	cmpl %eax, %ecx
	jne foo
	.data
	call foo
