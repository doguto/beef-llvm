# Dominator trees and loops of upstream's test inputs print the same as upstream's.
scripts/compare-analysis.py 'print<domtree>,print<postdomtree>,print<loops>' 'Transforms/Loop*/*.ll' 'Transforms/SimplifyCFG/*.ll' \
	'Transforms/JumpThreading/*.ll' 'Transforms/StructurizeCFG/*.ll' 'Analysis/**/*.ll'
