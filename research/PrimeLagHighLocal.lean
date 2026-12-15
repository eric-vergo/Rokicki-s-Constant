/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighCoeff

/-! # Uniform cost of a prime in an arbitrary slot pattern -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band.High
variable {k : ℕ}

variable {m p : ℕ}

private theorem label_le (s : Finset (Fin m)) (e : Label m) : |labelWeight s e| ≤ 1 := by
  unfold labelWeight
  by_cases h : e = none
  · subst e
    split_ifs <;> norm_num
  rw [if_neg h]
  split_ifs <;> norm_num

theorem g_bound (hp : p.Prime) : 0 ≤ g p ∧ g p ≤ 1 ∧ g p ≤ 2/(p:ℝ) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₁ : (0:ℝ) < p := by linarith
  have h₂ : (0:ℝ) < p-1 := by linarith
  unfold g
  exact ⟨by positivity,(div_le_iff₀ h₂).mpr (by linarith),
    (div_le_div_iff₀ h₂ h₁).mpr (by linarith)⟩

private theorem coeff_bound (hp : p.Prime) (σ : Fin k → Fin m) (I : Slots k) (e : Label m)
    (h : I ≠ ∅ ∨ e ≠ none) : |coeff p σ I e| ≤ coeffCost k/(p:ℝ) := by
  obtain ⟨hg,h₁,h₂⟩ := g_bound hp
  have hd : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hw (J : Slots k) : |weight p I J| ≤ (2:ℝ)^k := by
    rw [weight,abs_mul,abs_pow,abs_pow,abs_of_nonneg hg]
    have hj : J.card ≤ k := by simpa using card_le_univ J
    refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hg h₁)).trans ?_
    exact (pow_le_pow_left₀ (abs_nonneg _) (show |-1-g p| ≤ 2 from
      abs_le.mpr ⟨by linarith,by linarith⟩) _).trans
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj)
  have hb : |if e = none then base p I else 0| ≤ 2/(p:ℝ) := by
    split
    · next he =>
        rw [base,abs_pow,abs_of_nonneg hg]
        exact (pow_le_of_le_one hg h₁ (card_pos.mpr
          (nonempty_iff_ne_empty.mpr (h.resolve_right (not_not.mpr he)))).ne').trans h₂
    rw [abs_zero]
    positivity
  have hu : ((choices I).card:ℝ) ≤ (2:ℝ)^k := by
    have hI : I.card ≤ k := by simpa using card_le_univ I
    have hc : (choices I).card ≤ 2^k := (card_le_card (erase_subset _ _)).trans
      ((card_powerset I).le.trans (Nat.pow_le_pow_right (by decide) hI))
    exact_mod_cast hc
  unfold coeff
  refine (abs_add_le ..).trans ((add_le_add hb (abs_sum_le_sum_abs ..)).trans ?_)
  have ht (J : Slots k) :
      |weight p I J * g p * labelWeight (J.image σ) e| ≤ (2:ℝ)^k * (2/(p:ℝ)) := by
    rw [abs_mul,abs_mul,abs_of_nonneg hg]
    exact (mul_le_of_le_one_right (by positivity) (label_le ..)).trans
      (mul_le_mul (hw _) h₂ hg (by positivity))
  refine le_trans (add_le_add le_rfl (sum_le_sum fun J _ ↦ ht J)) ?_
  rw [sum_const,nsmul_eq_mul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (by positivity))).trans ?_
  unfold coeffCost
  exact le_of_eq (by ring)

theorem slotLaw_proof : slotLaw k := by
  intro p hp m σ hs
  refine ⟨coeff p σ,fun I a ↦ coeff_eval hp σ a I,?_,coeff_bound hp σ,?_⟩
  · simp [coeff_generic,generic,choices,base]
  simp_rw [coeff_generic]
  exact generic_sum hp hs

end RokickiConstant.MarkedMoments.Lag.Band.High
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.slotLaw_proof
