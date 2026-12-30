# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Instructions in unusual notations; llvm-mc has to produce the same object file.
	.text
	add $1, %al
	add %ax, (%rdx)
	incl (%rax)
	push %rax; push $5; push $500; pushq foo
	pop %fs
	mov %ax, %ds
	mov %eax, %es
	movw %cx, %ss
	mov %rax, %ds
	mov %ds, %eax
	movabs $0x123456789, %rax
	mov $0x123456789, %rax
	mov $-1, %rax
	movabs 0x1122334455667788, %al
	mov foo, %eax
	mov %gs:(%rax), %rbx
	mov %fs:0, %rax
	movl %fs:foo@TPOFF, %eax
	lea (,%rax,8), %rcx
	lea foo(%rip), %rcx
	lea (%eax,%ecx), %edx
	lea (%rsp,%riz,2), %rax
	call *%rax
	call *(%rax)
	jmp *foo(,%rax,8)
	jmpq *%gs:(%rcx)
	call foo
	jmp foo@PLT
	{disp32} jmp foo
	{disp32} je .Lnear
	jne.d32 .Lnear
	movl.d32 8(%rax), %ecx
	{disp8} movl (%rax), %ecx
.Lnear:
	jecxz .Lnear
	loop .Lnear
	setneb %al
	sete (%rax)
	cmpltsd %xmm1, %xmm2
	cmpps $3, (%rax), %xmm2
	vcmpge_oqpd %ymm1, %ymm2, %ymm3
	vcmpngt_uqss (%rax), %xmm1, %k1 {%k2}
	vpcmpltub %zmm1, %zmm2, %k3
	vpcmpneqd (%rax){1to16}, %zmm2, %k3
	vpcmpeqb %xmm1, %xmm2, %xmm3
	vpcomgtub %xmm1, %xmm2, %xmm3
	rep stosq
	repne scasb
	repz; cmpsb
	rep ret
	lock/incl (%rax)
	notrack jmp *%rax
	data16 xchg %ax, %ax
	rex64
	cs nop
	movsb
	movsd
	movsl (%rsi), (%rdi)
	movsq %fs:(%rsi), %es:(%rdi)
	movsd (%rax), %xmm0
	lodsl
	lodsb (%esi)
	stosw %ax, (%rdi)
	insb
	insl (%dx), %es:(%rdi)
	outsw
	outb %al, (%dx)
	inb (%dx), %al
	in $5, %eax
	out %eax, %dx
	xlat
	xlatb (%rbx)
	fsub
	fdivr
	fadd %st(1)
	fadd %st, %st(3)
	fld %st(2)
	flds (%rax)
	fldl (%rax)
	fldt (%rax)
	fildll (%rax)
	fstsw %ax
	fstcw (%rax)
	finit
	fsave (%rax)
	fnstsw
	int $3
	int $0x80
	shl %eax
	shll $1, (%rax)
	sar $1, %rdx
	rol $2, %cl
	rcr %cl, %rdx
	shld $3, %eax, %ecx
	shld %cl, %eax, %ecx
	shld %eax, %ecx
	imul $3, %eax
	imul $300, (%rdx), %ecx
	xchg %rax, %rcx
	xchg %eax, %eax
	test %eax, (%rcx)
	test (%rcx), %eax
	cwtl; cltq; cqto; cbw; cdqe; cqo; cltd; cwd
	movzbl %al, %eax
	movzb (%rax), %ecx
	movsbq %al, %rax
	movslq %eax, %rcx
	movsxd %eax, %rcx
	movzx %al, %ecx
	cmovzl %eax, %ecx
	cmove %rax, %rcx
	enter $8, $1
	bswap %eax
	mov %cr0, %rax
	mov %rax, %dr7
	mov %db3, %rax
	movd %eax, %xmm1
	movq %xmm1, %rax
	movd %rax, %xmm3
	pextrw $1, %xmm2, %eax
	pinsrw $2, %eax, %xmm1
	cvtsi2sd %eax, %xmm0
	cvtsi2sdq (%rax), %xmm0
	cvttsd2si %xmm1, %rax
	blendvps %xmm0, %xmm1, %xmm2
	blendvps %xmm1, %xmm2
	pclmulqdq $17, %xmm1, %xmm2
	pclmulhqhqdq %xmm1, %xmm2
	vmovaps %xmm8, %xmm1
	{vex3} vmovaps %xmm8, %xmm1
	{evex} vmovaps %xmm8, %xmm1
	{vex} vpdpbusd %xmm1, %xmm2, %xmm3
	vaddps %xmm9, %xmm1, %xmm2
	vaddsubps %xmm9, %xmm1, %xmm2
	vaddps {rn-sae}, %zmm1, %zmm2, %zmm3
	vaddps {rz-sae}, %zmm1, %zmm2, %zmm3 {%k1} {z}
	vmaxpd {sae}, %zmm1, %zmm2, %zmm3{z}{%k4}
	vaddpd 64(%rax), %zmm1, %zmm2
	vaddpd 8(%rax){1to8}, %zmm1, %zmm2
	vcvtpd2psx (%rax), %xmm1
	vcvtpd2psy (%rax), %xmm1
	vcvtpd2ps (%rax){1to2}, %xmm1
	vgatherdps %xmm1, (%rax,%xmm2,4), %xmm3
	vgatherdps (%rax,%zmm2,4), %zmm3 {%k1}
	vp2intersectd %xmm1, %xmm2, %k2
	kmovw %k1, %eax
	vpermil2ps $1, %xmm1, %xmm2, %xmm3, %xmm4
	tdpbssd %tmm1, %tmm2, %tmm3
	tileloadd (%rax,%rcx), %tmm2
	bndmk (%rax), %bnd1
	add %r16, %r17
	add %rax, %rbx, %rcx
	{nf} add %rax, %rbx
	{evex} add %rax, %rbx
	{evex} cmp %rax, %rbx
	{evex} testl $5, (%rax)
	ccmpe {dfv=cf, of} %rax, %rbx
	ctestne {dfv=} $5, %eax
	{rex} add %al, %bl
	{rex2} add %al, %bl
	PUSHQ %RAX
	Mov %EAX, %Ecx
	mov $foo, %eax
	mov $foo - .Lnear, %eax
	movq $foo@GOTPCREL, %rax
	addq foo@GOTPCREL(%rip), %rax
	movq foo@GOTTPOFF(%rip), %rax
	add $foo - . , %rax
	add $.Lnear - first, %rcx
first:
	sysexitl; sysretq; iretq; lretq; ljmp *(%rax); lcalll *(%rax)
	monitor; mwait; monitorx; clzero
	enqcmd (%rax), %rcx
	prefetchw (%rax); prefetcht0 (%rcx)
	nopw 8(%rax,%rcx); nop %eax
	ud2; ud1 %eax, %ecx; ud2a
