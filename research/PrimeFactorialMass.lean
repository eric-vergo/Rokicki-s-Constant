/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPairLongTargets

/-! # Reciprocal mass after removing small prime factors -/

open Finset Real
namespace RokickiConstant.PrimeTupleSelberg

private theorem factorial_step (B Y : ℕ) :
    B * reciprocalMass (harmonicSupport B.factorial Y) ≤
      ((B:ℝ)+1) * reciprocalMass (harmonicSupport (B+1).factorial Y) := by
  let S := harmonicSupport B.factorial Y
  have hs : S.filter (fun n ↦ ¬ (B+1) ∣ n) ⊆ harmonicSupport (B+1).factorial Y := by
    intro n hn
    obtain ⟨hn',hd⟩ := mem_filter.mp hn
    obtain ⟨hy,hc⟩ := mem_filter.mp hn'
    rw [Nat.factorial_succ]
    refine mem_filter.mpr ⟨hy,Nat.Coprime.mul_right ?_ hc⟩
    by_contra he
    obtain ⟨p,hp,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp he
    rcases (Nat.le_of_dvd (Nat.succ_pos B) h₂).eq_or_lt with rfl|ht
    · exact hd h₁
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hp,h₁,Nat.dvd_factorial hp.pos (Nat.le_of_lt_succ ht)⟩) hc
  have hu := reciprocalMass_multiples_le B.factorial Y (Nat.succ_pos B)
  rw [Nat.cast_succ,← div_eq_inv_mul,le_div_iff₀ (by positivity)] at hu
  have hv : reciprocalMass S ≤ reciprocalMass (S.filter ((B+1) ∣ ·)) +
      reciprocalMass (harmonicSupport (B+1).factorial Y) := by
    unfold reciprocalMass
    exact (sum_filter_add_sum_filter_not S ((B+1) ∣ ·) (fun n ↦ (n:ℝ)⁻¹)).symm.le.trans
      (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)))
  unfold S at hv
  linarith only [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (B:ℝ)+1),hu]

theorem factorialMassLaw_proof : factorialMassLaw := by
  intro B Y hB
  induction B,hB using Nat.le_induction with
  | base =>
    have h := log_le_mul_reciprocalMass (M := 1) (N := Y) (Y := Y) (by decide) (by simp)
    simpa using h
  | succ b _ ih =>
    rw [Nat.cast_succ]
    exact ih.trans (factorial_step b Y)

end RokickiConstant.PrimeTupleSelberg
