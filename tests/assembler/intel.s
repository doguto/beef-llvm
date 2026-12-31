# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
	.intel_syntax noprefix
	.set const, 12
	.text
start:
	# Memory with and without sizes
	mov	eax, [rax + 4*rcx - 8]
	mov	eax, dword ptr [rcx*4 + rax + 8]
	mov	eax, DWORD PTR fs:[rax][rcx*2]
	mov	rax, 16[rbx][8]
	mov	rax, [rbx].8
	mov	rax, qword ptr [rsp + 2*(3 + 1) - 0x10]
	mov	rax, [rax + rsp]
	mov	rax, gs:[0x28]
	mov	rax, fs:8
	mov	rcx, [rip + start]
	mov	rcx, start[rip]
	mov	rcx, [rip + external + 4]
	mov	ecx, external[4*rdx]
	mov	rcx, [rip + external@GOTPCREL]
	mov	byte ptr [r8], 1
	mov	word ptr [r8], -1
	mov	al, [r8d + r9d*8]
	inc	qword ptr [rdi]
	fld	tbyte ptr [rdi]
	fld	qword ptr [rdi]
	fadd	dword ptr [rdi]
	fadd	st(1), st
	fxch	st(3)
	lea	rax, [rax + rax*2 + const]
	push	qword ptr [rax]
	push	[rax]
	pop	[rax]
	push	5
	push	1000
	movups	xmm1, [rax]
	cvtsi2sd	xmm0, dword ptr [rax]
	vaddps	zmm1 {k1} {z}, zmm2, dword ptr [rax] {1to16}
	vaddps	zmm1 {k1}, zmm2, [rax + 64]
	vaddps	zmm1, zmm2, zmm3, {rz-sae}
	vgatherdps	zmm1 {k1}, [rax + 4*zmm2 + 8]
	vgatherqpd	ymm1, [rax + ymm2], ymm3
	{evex} add	eax, 5
	{disp32} mov	eax, [rbx]
	cmpneqps	xmm1, xmm2
	vcmpltpd	k1, zmm1, zmm2
	vpcmpltub	k1, zmm1, [rax]
	# Expressions
	mov	eax, 1 + 2 * 3
	mov	eax, (1 + 2) * 3
	mov	eax, 7 and 5 or 8
	mov	eax, 1 SHL 4 SHR 2
	mov	eax, 7 XOR 2
	mov	eax, NOT 5
	mov	eax, 17 mod 5
	mov	eax, 17 % 5 | 1 ^ 3 & 2
	mov	eax, -5 + ~3
	mov	eax, 40 / 5 << 1 >> 2
	mov	eax, const
	mov	eax, const + 1
	mov	eax, [rbx + const*2]
	mov	eax, offset start
	mov	rax, offset external + 8
	mov	rax, OFFSET external
	mov	eax, external
	# Branches
	jmp	start
	jmp	short start
	jne	short start
	jmp	rax
	jmp	[rax]
	jmp	qword ptr [rip + external]
	call	external
	call	[rip + external]
	call	external@PLT
	call	qword ptr [external]
1:	jmp	1b
	jmp	1f
1:	nop
	# Strings, input and output
	movsb
	movsd
	movsq
	movs	dword ptr es:[rdi], dword ptr [rsi]
	stosb
	stos	qword ptr [rdi], rax
	lods	al, byte ptr [rsi]
	scasb
	cmpsb
	rep movsb
	repne scasb
	lock add	dword ptr [rax], 1
	xacquire lock add	dword ptr [rax], 1
	in	al, dx
	out	dx, al
	insb
	outsd
	in	al, 5
	shl	eax
	shl	eax, 1
	shl	eax, cl
	imul	eax, 5
	imul	eax, ebx, 5
	fstsw	ax
	fstcw	word ptr [rax]
	xlatb
	ret	8
	movabs	rax, 0x1234567890
	mov	rax, 0x1234567890
	mov	eax, dword ptr [0x1234]
	enter	8, 0
	.att_syntax
	movl	$1, %eax
	movl	(%rax), %eax
	.intel_syntax
	mov	eax, ebx
	.cfi_startproc
	.cfi_def_cfa rsp, 16
	.cfi_offset rbx, -16
	.cfi_endproc
	.att_syntax prefix
	addq	%rax, %rbx
