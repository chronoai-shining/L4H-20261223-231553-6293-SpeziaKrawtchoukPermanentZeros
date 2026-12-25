import SpeziaOrder41Nonzero

example : (speziaMatrix 41).permanent ≠ 0 := SpeziaOrder41.nonzero
example : ((speziaMatrix 41).permanent : ZMod 31) = 26 := SpeziaOrder41.residue

#print axioms SpeziaOrder41.residue
#print axioms SpeziaOrder41.nonzero
