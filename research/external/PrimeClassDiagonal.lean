/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeClassVariation

/-! # Lower diagonal from a single nonzero reduced class -/

open Filter Finset Real
namespace RokickiConstant.PrimeClass

variable (q : ℕ) [NeZero q]

theorem shell_tally : ∀ᶠ n : ℕ in atTop, ∀ u : (ZMod q)ˣ,
    (n:ℝ) ≤ 2*q * (tally q (2*n) u - tally q n u) := by
  obtain ⟨K,c,hK,hc,h⟩ := variation_bound q
  have hq := NeZero.pos q
  filter_upwards [h,absorb hc 0 (4*q*K)] with n hv he u
  rw [rpow_zero,mul_one] at he
  have ht (i : ℕ) (hi : i ≤ 3*n) :
      |tally q i u - i / (q.totient:ℝ)| ≤ K*n*exp (-c * sqrt (log n)) :=
    (single_le_sum (f := fun v ↦ |tally q i v - i/(q.totient:ℝ)|)
      (fun _ _ ↦ abs_nonneg _) (mem_univ u)).trans ((le_abs_self _).trans (hv i hi))
  have h₁ := (abs_le.mp (ht n (by omega))).2
  have h₂ := (abs_le.mp (ht (2*n) (by omega))).1
  push_cast at h₂
  have h₃ : 4*q*(K*n*exp (-c * sqrt (log n))) ≤ (n:ℝ) := by
    rw [neg_mul,exp_neg,← div_eq_mul_inv,← mul_div_assoc]
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) n)]
  have h₄ : (n:ℝ) ≤ q * (n/(q.totient:ℝ)) := by
    have hp : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
    rw [← mul_div_assoc,le_div_iff₀ hp,mul_comm]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q)) (Nat.cast_nonneg _)
  rw [mul_div_assoc] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) q),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) q),h₃,h₄]

theorem lower_diagonal : ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, ∀ w : (ZMod q)ˣ → ℝ,
    (∃ u, 1 ≤ (d:ℝ) * |w u|) →
      (n:ℝ) ≤ 2*q*d^2 * ∑ k ∈ Ico n (2*n), w (coprimePrimeUnit q k)^2 := by
  filter_upwards [shell_tally q] with n ht d w hw
  obtain ⟨u,hu⟩ := hw
  have he : (1:ℝ) ≤ (d:ℝ)^2 * (w u)^2 := by
    simpa only [one_pow,mul_pow,sq_abs] using pow_le_pow_left₀ zero_le_one hu 2
  have hs := ht u
  unfold tally count at hs
  rw [← sum_Ico_eq_sub _ (by omega : n ≤ 2*n)] at hs
  rw [mul_assoc (2*(q:ℝ)),mul_sum (s := Ico n (2*n)) (a := (d:ℝ)^2)]
  refine hs.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦ ?_) (by positivity))
  split
  · next h =>
      have h' : coprimePrimeUnit q k = u := by
        rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,← coe_coprimePrimeUnit,
          Units.val_inj] at h
        exact h
      rwa [h']
  · positivity

end RokickiConstant.PrimeClass
#print axioms RokickiConstant.PrimeClass.lower_diagonal
