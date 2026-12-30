# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Macros, loops and conditions; llvm-mc has to produce the same object file.
	.data
	.macro values first, second=2, rest:vararg
	.byte \first, \second
	.ifnb \rest
	values \rest
	.endif
	.endm
	values 1
	values 3, 4, 5, 6, 7
	values second=9, first=8
	.macro label name:req
\name\()_suffix:
	.long \@
	.endm
	label one
	label two
	.macro counted
	.byte \+
	.endm
	counted
	counted
	.macro early n
	.byte 1
	.if \n
	.exitm
	.endif
	.byte 2
	.endm
	early 0
	early 1
	.macro nested
	.macro inner
	.byte 77
	.endm
	.endm
	nested
	inner
	.purgem inner
	.macro operation op, register
	\op $1, %\register
	.endm
	.text
	operation addl, eax
	operation op=subq register=rcx
	.data
	.rept 3
	.byte 1
	.rept 2
	.byte 2
	.endr
	.endr
	.irp name, a, b, (c + 1), 4
	.quad \name
	.endr
	.irpc digit, 1234
	.byte \digit
	.endr
	.altmacro
	.macro alternative a, b
	.byte a, \b
	.ascii "a&b"
	.endm
	alternative %1+2, <4>
	.noaltmacro
	x = 0
	.rept 4
	.byte x
	x = x + 1
	.endr

	.ifdef undefinedName
	.byte 100
	.elseif 0
	.byte 101
	.else
	.byte 102
	.endif
	.ifndef one_suffix
	.byte 103
	.endif
	.ifc abc, abc
	.byte 104
	.endif
	.ifnc abc, abd
	.byte 105
	.endif
	.ifeqs "a", "a"
	.byte 106
	.endif
	.ifeq x - 4
	.if 0
	.err
	.else
	.byte 107
	.endif
	.endif
	.iflt 1
	invalid statement (
	.endif
