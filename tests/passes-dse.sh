# dse changes upstream's tests in the same way as upstream and keeps MemorySSA right, apart from the files listed.
for list in tests/passes/dse*.txt; do
	scripts/compare-passes.py "$list"
done
