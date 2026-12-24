import SpeziaOrder32OuterExact
import SpeziaOrder32InnerExact

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace SpeziaOrder32

theorem residue : rho (speziaMatrix 32).permanent = 2 := by
  rw [permanent_mod_factor, outer_exact, inner_exact]
  decide +kernel

theorem nonzero : (speziaMatrix 32).permanent ≠ 0 := by
  intro h
  have impossible := residue
  rw [h, map_zero] at impossible
  exact (by decide : (0 : ZMod 7) ≠ 2) impossible

end SpeziaOrder32
