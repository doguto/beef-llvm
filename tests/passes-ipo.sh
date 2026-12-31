# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# The module passes, function-attrs, argpromotion, the lazy call graph and pipelines over its components change upstream's
# tests in the same way as upstream, apart from the files listed.
for list in tests/passes/{ipo-simple,globalopt,ipsccp,deadargelim,function-attrs,argpromotion,always-inline,inline,module-inline}{,-more}.txt \
	tests/passes/{lcg,cgscc-more,inline-cost,callgraph-sccs,globals-aa,inline-debug,strip-debug}.txt; do
	scripts/compare-passes.py "$list"
done
