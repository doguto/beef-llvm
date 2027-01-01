# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Instructions for 32-bit and 16-bit code, and changes between them.
	.text
	.code32
entry32:
	pushl	%ebp
	movl	%esp, %ebp
	movl	8(%ebp), %eax
	movl	table(,%eax,4), %ecx
	movl	counter, %edx
	movw	$1, (%bx,%si)
	movw	%ax, 300(%bp)
	incl	%eax
	decw	%cx
	pushal
	popal
	daa
	call	helper
	push	$5
	pop	%es
	movsb	(%si), (%di)
	lodsb
	jcxz	entry32
	jecxz	entry32
	lcall	$8, $entry32
	jmp	far_label
	je	far_label
	.p2align	4
	data16 nop
	addr16 nop
	movw	%ds, %ax
	movw	%ax, %ds
	vaddps	(%ecx,%edx,2), %ymm1, %ymm2
	ret
	.space	200
far_label:
	.code16
entry16:
	pushw	%bp
	mov	%sp, %bp
	movw	4(%bp), %ax
	movl	%eax, (%bx,%di)
	movl	(%esi,%ecx,4), %edx
	movb	counter, %al
	movl	$counter, %eax
	push	$5
	stosw
	cmpsb	%es:(%edi), (%esi)
	lgdt	descriptor
	lgdtl	descriptor
	data32 lgdt	descriptor
	call	helper
	calll	helper
	jmp	entry32
	jne	entry16
	{disp32} jmp	entry16
	ljmpl	$8, $entry32
	ljmpw	$8, $entry16
	mov	%ax, %ss
	mov	%ss, %eax
	.p2align	4
	.nops	7
	ret
	.code16gcc
	pushl	%ebp
	movl	%esp, %ebp
	call	helper
	movl	8(%ebp), %eax
	push	$1
	lodsl
	ret
	.intel_syntax noprefix
	.code16
	mov	ax, [si+bx+2]
	push	word ptr [bp+di]
	push	300
	call	[bx]
	.code32
	mov	eax, [ebx+ecx*2]
	push	300
	jmp	[eax]
	.att_syntax
	.code64
	movq	%rax, %rbx
	call	helper
	push	$5
	ret
	.data
descriptor:
	.long	0
counter:
	.long	0
table:
	.long	0
