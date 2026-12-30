# MemorySSA and its walker print what upstream prints, apart from the files listed.
for list in tests/passes/memoryssa*.txt; do
	scripts/compare-passes.py "$list"
done
