/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import research.SpectrumTransferTargets
import RokickiConstantPNT.ClassErrorLaw

/-!
# Every limiting error is admissible

Let a rule `G` read `P` modulo `m > 0`, and put `K = m` and `L = m Q_K`. Then `L` is a sign modulus
of level `K`, so the error of `G` tends to `2 (n₁ + n₂ (1 - E) + n₃ E) / φ(L)` with `E = {2ᴷρ}`
(`tendsto_modulusDisagreement_of_isSignModulus`). The resolved eligible classes are a proportion
`(1 - 2⁻ᴷ) / 2` of the reduced classes and the unresolved ones a proportion `2⁻ᴷ / 2`. With
`s = n₁ / #resolved` and `t = n₂ / #unresolved` the limit is `mixedError K s t`. The arithmetic
classification `mixtureRange_proof` then shows that it is admissible.
-/

open Filter Finset Real
open scoped Topology
namespace RokickiConstant.PNT.ModulusTargets

/-- The limiting error of a rule modulo `m` is a two-fraction mixture at level `m`. -/
theorem exists_mixedError_eq_of_tendsto {m : ℕ} (hm : 0 < m) (G : ℕ → Prop) {v : ℝ}
    (hv : Tendsto (disagreement m G) atTop (𝓝 v)) :
    ∃ s t : ℚ, s ∈ Set.Icc 0 1 ∧ t ∈ Set.Icc 0 1 ∧ mixedError m s t = v := by
  classical
  set K := m
  set L := m * predictionModulus K
  have hL : IsSignModulus L K := IsSignModulus.mul_predictionModulus hm le_rfl
  set F : ℕ → Prop := fun c ↦ G (c % m)
  have hlim := tendsto_modulusDisagreement_of_isSignModulus hL (dvd_mul_right m _) G
  have hv' := tendsto_nhds_unique hv hlim
  set E := binaryTail rokickiDigit K
  set A := #(resolvedWrongClasses L K F)
  set B := #(unresolvedYesClasses L K F)
  set C := #(unresolvedNoClasses L K F)
  set R := #(reducedClasses L fun c ↦ classSign c 0 ∧ ¬∀ k < K, classSign c (k + 1))
  set U := #(reducedClasses L fun c ↦ classSign c 0 ∧ ∀ k < K, classSign c (k + 1))
  have hBC : B + C = U :=
    card_reducedClasses_add_card_reducedClasses L (R := F) (fun c ↦ by rw [and_assoc])
      (fun c ↦ by rw [and_assoc])
  have hRU : U + R = #(reducedClasses L fun c ↦ classSign c 0) :=
    card_reducedClasses_add_card_reducedClasses L (R := fun c ↦ ∀ k < K, classSign c (k + 1))
      (fun c ↦ Iff.rfl) (fun c ↦ Iff.rfl)
  have hAR : A ≤ R := card_le_card (reducedClasses_mono fun c h ↦ ⟨h.1, h.2.1⟩)
  have hBU : B ≤ U := by omega
  have hφ : (0 : ℝ) < L.totient := by exact_mod_cast Nat.totient_pos.mpr hL.pos
  have hEl := card_eligibleClasses_div_totient hL.eight_dvd hL.pos
  have hUn := card_unresolvedClasses_div_totient hL
  rw [← hRU, Nat.cast_add] at hEl
  have hU : (U : ℝ) = (1 / 2) ^ (K + 1) * L.totient := by
    rw [← hUn]
    field_simp
    rfl
  have hR : (R : ℝ) = (1 / 2 - (1 / 2) ^ (K + 1)) * L.totient := by
    have : ((U : ℝ) + R) = 1 / 2 * L.totient := by
      rw [← hEl]
      field_simp
    linarith
  have hU₀ : (0 : ℝ) < U := by rw [hU]; positivity
  refine ⟨A / R, B / U, ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hAR) (by positivity)⟩,
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hBU) (by positivity)⟩, ?_⟩
  rw [hv']
  have hC : (C : ℝ) = U - B := by rw [← hBC]; push_cast; ring
  have hw : ((1 : ℝ) / 2) ^ K = 2 * U / L.totient := by
    rw [hU, pow_succ]
    field_simp
  have hs : (1 - ((1 : ℝ) / 2) ^ K) * ((A : ℚ) / R : ℚ) = 2 * A / L.totient := by
    push_cast
    rcases eq_or_ne R 0 with h0 | h0
    · have hA : A = 0 := by omega
      rw [hA, h0]
      simp
    · have hR₀ : (R : ℝ) ≠ 0 := by exact_mod_cast h0
      have h1w : 1 - ((1 : ℝ) / 2) ^ K = 2 * R / L.totient := by
        rw [hR, pow_succ]
        field_simp
      rw [h1w]
      field_simp
  simp only [mixedError]
  rw [hs, hw, hC]
  push_cast
  field_simp
  ring

/-- **Necessity.** Every limiting error of a deterministic congruence rule is admissible. -/
theorem errorNecessity_proof : errorNecessity := by
  rintro v ⟨m, hm, G, hv⟩
  obtain ⟨s, t, hs, ht, hst⟩ := exists_mixedError_eq_of_tendsto hm G hv
  exact (mixtureRange_proof v).mp ⟨m, s, t, hs, ht, hst⟩

end RokickiConstant.PNT.ModulusTargets

#print axioms RokickiConstant.PNT.ModulusTargets.errorNecessity_proof
