# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Passes that use profiles give the same module as upstream, apart from the files that are listed.
for list in pseudo-probe sample-profile pgo-instr instrprof pgo-other-inputs pgo-pipeline pgo-pipeline-samples pgo-pipeline-counters misexpect memprof memprof-messages; do
	scripts/compare-passes.py "tests/passes/$list.txt"
done
