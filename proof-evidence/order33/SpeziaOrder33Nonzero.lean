import SpeziaOrder33OuterExact
import SpeziaOrder33InnerExact

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace SpeziaOrder33

theorem residue : rho (speziaMatrix 33).permanent = 9 := by
  rw [permanent_mod_factor, outer_exact, inner_exact]
  decide +kernel

theorem nonzero : (speziaMatrix 33).permanent ≠ 0 := by
  intro h
  have impossible := residue
  rw [h, map_zero] at impossible
  exact (by decide : (0 : ZMod 23) ≠ 9) impossible

end SpeziaOrder33
