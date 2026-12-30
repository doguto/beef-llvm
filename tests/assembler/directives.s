# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Directives and expressions; llvm-mc has to produce the same object file.
	.file "directives.s"
	.ident "some compiler"
	.version "01.01"
	.text
	.p2align 4, , 10
	.globl first, second
	.hidden first
	.weak weakSymbol
	.type first, @function
	.type second, %object
	.type third, STT_TLS
	.type fourth, "gnu_indirect_function"
first:	nop; nop /* a comment
	over two lines */ ; ret // the end
fourth: ret
	.even
	.align 8, 0x90
	.balign 16
	.balignw 8, 0x9090
second: .byte 1, 0x7f, 0b101, 017, 'a', '\n', -1
	.2byte 65535, -32768
	.4byte second - first, . - first, second
	.8byte first + 4, 1 << 40
	.octa 0x0123456789abcdef0011223344556677, 5
	.float 1.5, -2, 0x1p3, inf, nan
	.double 3.25, 1e10, -infinity
	.ascii "a\tb", "c\\\"" "d\x41\7"
	.string "one", "two"
	.uleb128 300, second - first
	.sleb128 -300
	.zero 5
	.skip 3, 0xcc
	.space 2
	.fill 3, 2, 0x1234
	.fill 2
	.dcb.w 2, 7
	.ds.l 2

	.set constant, 1 + 2 * 3
	.equ other, constant | 8
	constant = constant + 1
	.long constant, other
	constant = 100
	.long constant, 7 / 2, 7 % 4, -7 / 2, !0, ~5, 3 == 3, 3 != 3, 2 < 1, 1 || 0, 1 && 0, 6 ^ 3, 6 & 3, 1 + 2 << 3, 0xf0 >> 4, -16 >> 60
	.equiv alias, first
	.quad alias, alias + 1
	reg = %rax
	movq reg, 8(reg, %rcx, 2)
	index = 4
	movl index(%rsp), %eax
	movl (index + 4)(%rsp), %eax
	movl $index, %eax

1:	jmp 1f
1:	jmp 1b
	jmp 2f
	jne 1b
2:	.long 1b - 2b

	.section .rodata.str1.1,"aMS",@progbits,1
.Lstring: .asciz "text"
	.section .rodata.cst8,"aM",@progbits,8
	.quad 1
	.section .text.group,"axG",@progbits,signature,comdat
signature: ret
	.section .linked,"ao",@progbits,first
	.quad 0
	.section .unique,"a",@progbits,unique,3
	.byte 1
	.section .unique,"a",@progbits,unique,4
	.byte 2
	.section .numbered,"a",@0x7fffffff
	.byte 3
	.section .init_array
	.quad first
	.section .retained,"awR",@progbits
	.byte 1
	.section .excluded,"e"
	.byte 2
	.section "quoted name","a"
	.byte 2
	.previous
	.byte 3
	.pushsection .data
	.quad .Lstring
	.pushsection .bss
	.zero 10
	.popsection
	.byte 4
	.popsection
	.byte 5
	.bss
	.lcomm local, 16
	.comm common, 32, 16
	.comm small, 4
	.local localCommon
	.comm localCommon, 8, 8
	.tbss
third: .zero 4
	.tdata
	.long 4
	.data
	.weakref reference, target
	.quad reference
	.org . + 8
	.org 200, 1
	.size second, . - .Lstart
.Lstart:
	.long first@PLT, third@TPOFF
	.symbolWithDots = 5
	.long .symbolWithDots
"strange name": .long "strange name" - .
	.section .note.GNU-stack,"",@progbits
# 1 "other.c"
	.byte 1
