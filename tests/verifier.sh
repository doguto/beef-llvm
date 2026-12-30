# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# The verifier accepts and rejects the same inputs as upstream's, for the same reasons, apart from those listed.
for list in tests/verifier/*.txt; do
	scripts/compare-verifier.py "$list"
done
