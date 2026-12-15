/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.GapModDyadic
import research.GapGridSharp

/-! # Orbit rigidity with the bounded-span input discharged on Lean 4.33 -/

open Filter Real
namespace RokickiConstant.GapModel.MovingMod
open ErdosPrimeSeries

theorem simultaneous_grid_returns {a : ℕ → ℕ} (ha : aligned a) {x z : ℕ → ℕ} {u v : ℝ}
    (hx : realizes a x u) (hz : realizes a z v) (ε : ℝ) (hε : 0 < ε) (M : ℕ) :
    ∃ l ≥ M, ∃ i j : ℤ, |2^l * (u-primeSeries)-i| < ε ∧
      |2^l * (v-primeSeries)-j| < ε :=
  gridOrbitLaw_proof fixedClusters_proof a ha x z u v hx hz ε hε M

/-- The rational part of the difference set is precisely the dyadic rationals. -/
theorem rational_grid_differences {a : ℕ → ℕ} (ha : aligned a) (r : ℚ) :
    (∃ x z u v, realizes a x u ∧ realizes a z v ∧ u-v = r) ↔ dyadic (r:ℝ) :=
  rational_difference_iff fixedClusters_proof ha r

theorem rational_prime_correction {a : ℕ → ℕ} (ha : aligned a) {x : ℕ → ℕ} {u : ℝ}
    (hx : realizes a x u) (r : ℚ) (hr : u-primeSeries = r) : dyadic (u-primeSeries) :=
  rational_correction fixedClusters_proof ha hx r hr

#print axioms signed_bound
#print axioms simultaneous_grid_returns
#print axioms rational_grid_differences
#print axioms rational_prime_correction
#print axioms sharpGridLaw_proof

end RokickiConstant.GapModel.MovingMod
