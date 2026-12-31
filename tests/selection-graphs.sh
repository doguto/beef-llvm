# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# SelectionDAGBuilder makes sound graphs of upstream's tests for x86-64 ELF, apart from the files listed.
scripts/compare-graphs.py check tests/codegen/x86-graphs.txt
# Programs that an interpreter runs on these graphs print the same as those that llc compiles.
scripts/compare-graphs.py run tests/codegen/{abi,floats,ints}-O{0,2}.ll tests/graphs/shapes.ll
scripts/compare-graphs.py random 1 60
# The first run of the combiner does not change what they do.
scripts/compare-graphs.py --combine run tests/codegen/{abi,floats,ints}-O{0,2}.ll tests/graphs/shapes.ll
scripts/compare-graphs.py --combine random 100 60
