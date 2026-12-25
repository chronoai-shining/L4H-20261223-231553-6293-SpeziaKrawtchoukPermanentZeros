import SpeziaOrder36OuterExact
import SpeziaOrder36InnerExact

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace SpeziaOrder36

theorem residue : rho (speziaMatrix 36).permanent = 10 := by
  have hOuter := SpeziaCore.cast_mod_eq 11 _ _ outer_exact
  have hInner := SpeziaCore.cast_mod_eq 11 _ _ inner_exact
  rw [permanent_mod_factor]
  change (↑outside.permanent : ZMod 11) * ↑inside.permanent = 10
  rw [hOuter,hInner]
  decide +kernel

theorem nonzero : (speziaMatrix 36).permanent ≠ 0 := by
  intro h
  have impossible := residue
  rw [h, map_zero] at impossible
  exact (by decide : (0 : ZMod 11) ≠ 10) impossible

end SpeziaOrder36
