import SpeziaOrder41OuterExact
import SpeziaOrder41InnerExact

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace SpeziaOrder41

theorem residue : rho (speziaMatrix 41).permanent = 26 := by
  have hOuter := SpeziaCore.cast_mod_eq 31 _ _ outer_exact
  have hInner := SpeziaCore.cast_mod_eq 31 _ _ inner_exact
  rw [permanent_mod_factor]
  change (↑outside.permanent : ZMod 31) * ↑inside.permanent = 26
  rw [hOuter,hInner]
  decide +kernel

theorem nonzero : (speziaMatrix 41).permanent ≠ 0 := by
  intro h
  have impossible := residue
  rw [h, map_zero] at impossible
  exact (by decide : (0 : ZMod 31) ≠ 26) impossible

end SpeziaOrder41

