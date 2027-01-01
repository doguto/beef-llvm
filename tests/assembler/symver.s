# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# options:
# options: -save-temp-labels
	.text
	.globl	defined1, defined2, defined3
defined1:
	call	undefined1
	call	undefined2@PLT
	call	defined2
	jmp	defined3
defined2:
	call	defined4
defined3:
.Llocal:
	nop
defined4:
	ret
	.symver	defined1, foo@V1
	.symver	defined2, foo@@V2
	.symver	defined3, bar@@@V2
	.symver	undefined1, baz@V1
	.symver	undefined2, qux@@@V3
	.symver	defined4, local@V1, remove
	.weak	weak1
weak1:
	leaq	weak1(%rip), %rax
	.quad	.Llocal
	.symver	weak1, w@V1
	.addrsig
	.addrsig_sym defined3
	.addrsig_sym .Llocal
	.addrsig_sym undefined1
	.addrsig_sym nowhere
