# memcpyopt changes upstream's tests in the same way as upstream and keeps MemorySSA right, apart from the files listed.
for list in tests/passes/memcpyopt*.txt; do
	scripts/compare-passes.py "$list"
done
