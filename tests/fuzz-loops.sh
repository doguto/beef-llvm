# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# The loop passes and the printer of scalar evolution do the same as upstream to random loops.
scripts/fuzz-loops.py 1 60 'loop(loop-rotate),print<scalar-evolution>' 'loop(loop-rotate,indvars),verify<scalar-evolution>' \
	'loop(loop-rotate,loop-idiom,indvars,loop-deletion),loop-unroll<runtime;partial>' \
	'simplifycfg,loop-mssa(licm),loop(loop-rotate,indvars,loop-idiom,loop-deletion,loop-unroll-full),simplifycfg,gvn' \
	'loop(loop-rotate,indvars),loop-reduce' 'loop-reduce'
