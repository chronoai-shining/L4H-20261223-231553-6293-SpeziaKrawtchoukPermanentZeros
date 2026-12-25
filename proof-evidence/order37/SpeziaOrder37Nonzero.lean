import SpeziaOrder37OuterExact
import SpeziaOrder37InnerExact

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace SpeziaOrder37

theorem residue : rho (speziaMatrix 37).permanent = 18 := by
  rw [permanent_mod_factor, outer_exact, inner_exact]
  decide +kernel

theorem nonzero : (speziaMatrix 37).permanent ≠ 0 := by
  intro h
  have impossible := residue
  rw [h, map_zero] at impossible
  exact (by decide : (0 : ZMod 29) ≠ 18) impossible

end SpeziaOrder37
