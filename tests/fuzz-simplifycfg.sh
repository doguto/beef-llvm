# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# simplifycfg does the same as upstream to random functions, with few options and with those of the end of the pipeline.
scripts/fuzz-passes.py 1-60,282,366,476,965 simplifycfg \
	'simplifycfg<bonus-inst-threshold=2;forward-switch-cond;switch-range-to-icmp;switch-to-arithmetic;switch-to-lookup;no-keep-loops;hoist-common-insts;sink-common-insts;speculate-unpredictables>'
