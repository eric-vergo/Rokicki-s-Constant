/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseOrbitBound
import research.external.CrossBaseLayers
import research.external.CrossBaseOrbit

/-! # Reduced odd denominators of the two prime combinations -/

namespace RokickiConstant.External

open CrossBase

/-- The signed rotation obstruction on prime factors of the denominator
raises the three-layer threshold. No bound on the dyadic part is needed. -/
theorem three_mul_add_sub_digitSeries_fourth_orbit_bound : orbitBound := by
  intro Q t A ho hc h
  rcases three_mul_add_sub_digitSeries_fourth_reduced_layers Q t A ho hc h with he | ⟨ht, -⟩
  · exact .inl he
  · exact .inr ⟨ht, Orbit.lower_bound ho ht (fun q R n he hr ↦
      three_mul_add_sub_digitSeries_fourth_factor_orbit Q q R n t A ho hc he hr h)⟩

end RokickiConstant.External

#print axioms RokickiConstant.External.three_mul_add_sub_digitSeries_fourth_orbit_bound
