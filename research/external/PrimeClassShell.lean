/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeClassMixedTargets
import research.external.PrimeClassRate

/-! # Common accuracy on both moduli and both prime ranks of a shell -/

open Finset Filter Real Erdos696
namespace RokickiConstant.PrimeClass

theorem shell_accurate (q : ℕ) [NeZero q] (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ ℓ : ℕ, 0 < ℓ → (ℓ:ℝ) ≤ (log n)^A →
      ∃ L E : ℝ, accurate q n ℓ L E ∧ 0 ≤ E ∧ q*E ≤ n/(ℓ:ℝ)^2 := by
  obtain ⟨C,c,hC,hc,h⟩ := progressionLaw_proof q (1+A) (by positivity)
  have ht : Tendsto (fun n : ℕ ↦ 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (by intro n; dsimp; omega) tendsto_id
  filter_upwards [h,ht.eventually h,eventually_gt_atTop 1,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (q:ℝ),
    absorb hc (2*(A:ℝ)) (q*(3*C))]
    with n h₁ h₂ hn hq ha ℓ hp hl
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hl₀ := log_pos hn'
  have hl₂ := log_le_log (by positivity : (0:ℝ) < n)
    (show (n:ℝ) ≤ ↑(2*n) by exact_mod_cast (by omega : n ≤ 2*n))
  let E := 3*C * swError c n
  have hE : 0 ≤ E := mul_nonneg (by positivity) (swError_nonneg (by positivity) c)
  refine ⟨main q (2*n) - main q n,E,?_,hE,?_⟩
  · intro m hmq a hcop
    change (q:ℝ) ≤ log n at hq
    have hqp := NeZero.pos q
    have hm : 0 < m := by rcases hmq with h | h <;> rw [h] <;> positivity
    have hmul : m ≤ q*ℓ := by
      rcases hmq with h | h <;> rw [h]
      · exact Nat.le_mul_of_pos_right q hp
    have he : (m:ℝ) ≤ (log n)^(1+(A:ℝ)) := by
      rw [Real.rpow_add hl₀,Real.rpow_one,Real.rpow_natCast]
      exact (Nat.cast_le.mpr hmul).trans (by rw [Nat.cast_mul]; gcongr)
    have hd : q ∣ m := by rcases hmq with rfl | rfl <;> simp
    have e₁ := h₁ m hm hd he a hcop
    have e₂ := h₂ m hm hd (he.trans (Real.rpow_le_rpow hl₀.le hl₂ (by positivity))) a hcop
    have hu : swError c (2*n:ℕ) ≤ 2*swError c n := by
      unfold swError
      rw [← mul_assoc,Nat.cast_mul,Nat.cast_ofNat]
      push_cast at hl₂
      exact mul_le_mul_of_nonneg_left (exp_monotone
        (mul_le_mul_of_nonpos_left (sqrt_le_sqrt hl₂) (neg_nonpos.mpr hc.le))) (by positivity)
    rw [sub_div,abs_le]
    rw [abs_le] at e₁ e₂
    unfold E
    constructor <;> linarith only [e₁.1,e₁.2,e₂.1,e₂.2,mul_le_mul_of_nonneg_left hu hC.le]
  · rw [mul_comm (2:ℝ),Real.rpow_mul hl₀.le,Real.rpow_natCast,Real.rpow_two] at ha
    have hm := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg ℓ) hl 2)
      (by positivity : 0 ≤ q*(3*C))).trans ha
    apply (le_div_iff₀ (by positivity)).mpr
    unfold E swError
    rw [neg_mul,exp_neg]
    field_simp
    linarith only [hm]

end RokickiConstant.PrimeClass
#print axioms RokickiConstant.PrimeClass.shell_accurate
