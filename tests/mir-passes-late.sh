# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# The same as mir-passes.sh for the passes at the end, those of X86, and those that rarely find something to do.
for list in branch-folder block-placement stack-slot-coloring machine-latecleanup machine-combiner init-undef lrshrink post-RA-sched cfi-instr-inserter \
	break-false-deps x86-fixup-setcc x86-expand-pseudo x86-execution-domain-fix x86-fixup-bw-insts x86-fixup-leas x86-fixup-inst-tuning \
	x86-fixup-vector-constants x86-compress-evex x86-ranges x86-return-thunks x86-fp-stackifier x86-flags-copy-lowering x86-cf-opt x86-cmov-conversion \
	x86-optimize-leas x86-avoid-sfb x86-domain-reassignment x86-dyn-alloca-expander x86-machine-passes regallocfast; do
	scripts/compare-mir.py "tests/mir/$list.txt"
done
