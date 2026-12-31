# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Dominator trees and loops of upstream's test inputs print the same as upstream's.
scripts/compare-analysis.py 'print<domtree>,print<postdomtree>,print<loops>' 'Transforms/Loop*/*.ll' 'Transforms/SimplifyCFG/*.ll' \
	'Transforms/JumpThreading/*.ll' 'Transforms/StructurizeCFG/*.ll' 'Analysis/**/*.ll'
# So do branch probabilities and block frequencies.
scripts/compare-analysis.py 'print<branch-prob>,print<block-freq>' 'Transforms/Loop*/*.ll' 'Transforms/SimplifyCFG/*.ll' 'Transforms/JumpThreading/*.ll' 'Analysis/**/*.ll'
