/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.GapModDyadic
import research.GapGridUnion

/-! # Uniform grid rigidity with the actual bounded-span input -/

open MeasureTheory
namespace RokickiConstant.GapModel.MovingMod
open ErdosPrimeSeries

theorem flexible_null : volume family = 0 :=
  (familyLaw_proof fixedClusters_proof).1

theorem flexible_returns {u v : ℝ} (hu : u ∈ family) (hv : v ∈ family)
    (ε : ℝ) (hε : 0 < ε) (M : ℕ) :
    ∃ l ≥ M, ∃ i j : ℤ, |2^l*(u-primeSeries)-i| < ε ∧ |2^l*(v-primeSeries)-j| < ε :=
  (familyLaw_proof fixedClusters_proof).2.1 u hu v hv ε hε M

theorem flexible_differences (r : ℚ) :
    (∃ u ∈ family, ∃ v ∈ family, u-v = r) ↔ dyadic (r:ℝ) :=
  (familyLaw_proof fixedClusters_proof).2.2 r

theorem flexible_correction {u : ℝ} (h : u ∈ family) (r : ℚ)
    (hr : u-primeSeries = r) : dyadic (r:ℝ) :=
  (flexible_differences r).mp ⟨u,h,primeSeries,prime_mem_family,hr⟩

#print axioms minorant_aligned
#print axioms mem_family_of_modulus
#print axioms flexible_null
#print axioms flexible_returns
#print axioms flexible_differences
#print axioms flexible_correction

end RokickiConstant.GapModel.MovingMod
