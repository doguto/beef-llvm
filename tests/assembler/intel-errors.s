# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
	.intel_syntax noprefix
	mov	[rax], 1
	mov	eax, [rax
	mov	eax, [rax + rbx + rcx]
	mov	eax, [rax*3]
	mov	eax, [rax - rbx]
	mov	eax, [rax + ebx]
	mov	eax, dword [rax]
	mov	eax, dword ptr ebx
	mov	eax, rip
	mov	eax, --4
	mov	eax, 4 +
	mov	eax, 4)
	mov	eax, [rbx]+4
	mov	eax, 5 shl
	mov	eax, [foo + bar]
	mov	eax, nOt 5
	mov	eax, [bx]
	mov	eax, [2*bx]
	mov	eax, ebx:[rax]
	mov	eax, qword ptr [rax]
	inc	[rax]
	fld	[rax]
	jmp	offset foo
	frob	eax
	add	eax, bl
	movl	eax, ebx
	vaddps	xmm1, xmm2
	vaddps	zmm1, zmm2, [rax] {1to8}
	mov	eax, [rax + 0x123456789]
	mov	eax, [rax -4*rbx]
	vpermil2pd	xmm1, xmm2, xmm3, xmm4, 16
	ccmpeq	{dfv=of,sf,zf,cf,of} rbx, rax
	{load} mov	eax, ebx
	aam
	lods	al, byte ptr [rdi]
	.att_syntax noprefix
	.intel_syntax prefix
	mov	%eax, 1 2
	mov	$1, %eax
