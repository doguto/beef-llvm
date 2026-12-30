# The alias analyses answer all pairs of accesses in upstream's tests as upstream does, apart from the files listed.
for list in tests/passes/aa*.txt; do
	scripts/compare-passes.py "$list"
done
