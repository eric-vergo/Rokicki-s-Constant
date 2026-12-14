/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionNormBound
import research.DeletionGapBound

/-! # A single algebraic switched reading determines the exact Mahler type -/

open Filter Polynomial NumberField Real
namespace RokickiConstant.SparseDeletion

theorem exactCriterion_proof : exactCriterion := by
  intro a h
  let β := primeReading (selector a)
  let d := (minpoly ℚ β).natDegree
  have hd : 0 < d := minpoly.natDegree_pos h.isIntegral
  obtain ⟨ht, hi⟩ := switchedCriterion_proof a (minpoly ℚ β)
    (minpoly.ne_zero h.isIntegral) (minpoly.aeval ℚ β)
  refine ⟨ht, hd, hi, ?_⟩
  intro e he
  let K := IntermediateField.adjoin ℚ ({β} : Set ℝ)
  let : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
    (fun x hx ↦ by obtain rfl : x = β := hx; exact h.isIntegral)
  let : NumberField K := NumberField.of_module_finite ℚ K
  let σ : K →+* ℝ := K.subtype
  let z : K := ⟨β, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  have hr : Module.finrank ℚ K = d := IntermediateField.adjoin.finrank h.isIntegral
  obtain ⟨b, _, hb, _, _, hx⟩ := controlled.constant σ (fun _ ↦ 0) z
  obtain ⟨w, hw, hw', _⟩ := hx 0
  have hwz : w = (b : K)*z := σ.injective (by simpa using hw')
  rw [hwz] at hw
  let C := (b : ℝ)^(e*d) * ((e+1 : ℝ)*(house z+4)^e)^(d-1) * ((e+1 : ℝ)*e*3^e*4+1)
  have hpos := house_nonneg z
  have hC : 0 ≤ C := by unfold C; positivity
  unfold finiteAt
  filter_upwards [gap_bound hd (2*e*d) C, eventually_ge_atTop 1] with H hg hH
  obtain ⟨k, hk⟩ := hg
  intro P hn hp hc
  have hl := inverse_bound σ a (show σ z = primeReading (selector a) from rfl)
    hb hw hd hr he (by exact_mod_cast hH) hn hp hc k
  by_contra! hlt
  rw [show 2*e*d*(2*d)+2*d = 4*d^2*e+2*d by ring] at hk
  exact (not_lt_of_ge hl) ((mul_le_mul_of_nonneg_left
    (add_le_add_left hlt.le _) (by positivity)).trans_lt hk)

end RokickiConstant.SparseDeletion
