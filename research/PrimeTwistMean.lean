/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeTwist

/-! # A primitive mean for unweighted prime twists -/

open Finset Real
namespace RokickiConstant.MarkedMoments

private theorem mass_unweight {X Z d Q : ℕ} (hx : 3 ≤ X) (hz : X ≤ Z) (hd : d ∈ Icc 1 Q)
    (E : ∀ d, DirichletCharacter ℂ d → ℝ)
    (he : ∀ d (χ : DirichletCharacter ℂ d), χ.IsPrimitive → ∀ y ∈ Icc 2 Z,
      ‖mangoldtTwist χ y‖ ≤ E d χ) :
    primitiveMass (fun _ χ ↦ ‖primeTwist X Z χ‖) d ≤
      (2 * primitiveMass E d + 2 * sqrt Z * log Z * Q) / log X := by
  obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
  let : NeZero d := ⟨by omega⟩
  let S := {χ : DirichletCharacter ℂ d // χ.IsPrimitive}
  let : Fintype S := Fintype.ofFinite _
  have hcard : Fintype.card S ≤ Q := by
    have hm : Fintype.card S ≤ Fintype.card (DirichletCharacter ℂ d) :=
      Fintype.card_subtype_le _
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at hm
    rw [← Nat.card_eq_fintype_card]
    exact hm.trans ((Nat.totient_le d).trans hd₂)
  have hl := log_pos (by exact_mod_cast (show 1 < X by omega) : (1 : ℝ) < X)
  have hl' := log_pos (by exact_mod_cast (show 1 < Z by omega) : (1 : ℝ) < Z)
  refine le_trans (sum_le_sum (s := (univ : Finset S)) (fun χ _ ↦
    primeTwistLaw_proof X Z d χ.val (E d χ.val) hx hz (he d χ.val χ.property))) ?_
  rw [← sum_div, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
    mul_comm (Fintype.card S : ℝ)]
  apply div_le_div_of_nonneg_right _ hl.le
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by positivity))

theorem primeTwistMean_of_primitive (h : primitiveMeanLaw) : primeTwistMeanLaw := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro X Z Q hx hz hz' hq
  obtain ⟨E,_,he,hs⟩ := h Z Q hz' hq
  refine (sum_le_sum fun _ hd ↦ mass_unweight hx hz hd E he).trans ?_
  rw [← sum_div, sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc,
    show Q + 1 - 1 = Q from by omega, nsmul_eq_mul]
  apply div_le_div_of_nonneg_right _ (log_nonneg (by exact_mod_cast (show 1 ≤ X by omega)))
  exact add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num)) (le_of_eq (by ring))

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.primeTwistLaw_proof
#print axioms RokickiConstant.MarkedMoments.primeTwistMean_of_primitive
