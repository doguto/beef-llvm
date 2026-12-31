# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# The remaining function and loop passes of the default pipelines, and these pipelines, change upstream's tests in the same
# way as upstream, apart from the files listed.
for list in tests/passes/{aggressive-instcombine,assumptions,constraint-elimination,correlated-propagation,jump-threading,simple-loop-unswitch,vector-combine,access-info,loop-versioning}{,-more}.txt \
	tests/passes/{tailcallelim,div-rem-pairs,mldst-motion,float2int,speculative-execution,lower-expect,move-auto-init,libcalls-shrinkwrap}.txt \
	tests/passes/{scalar-small-more,callsite-splitting,lazy-value-info,loop-instsimplify,loop-simplifycfg,loop-sink,loop-small-more}.txt \
	tests/passes/default-{o1,o2,o3,os,oz}.txt; do
	scripts/compare-passes.py "$list"
done
