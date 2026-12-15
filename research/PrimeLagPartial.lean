/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagMassTargets
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Partial summation of every fixed power of the shift loss -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag
open PrimeTupleSelberg

theorem partial_bound {f g : ℕ → ℝ} {C : ℝ}
    (hf : ∀ X : ℕ, ∑ i ∈ Ioc 0 X, f i ≤ C * X)
    (hg : ∀ i : ℕ, 0 < i → g (i+1) ≤ g i) (hp : ∀ i, 0 ≤ g i) (X : ℕ) :
    ∑ i ∈ Ioc 0 X, f i * g i ≤ C * ∑ i ∈ Ioc 0 X, g i := by
  suffices h : ∑ i ∈ Ioc 0 X, f i * g i + (C * X - ∑ i ∈ Ioc 0 X, f i) * g (X+1) ≤
      C * ∑ i ∈ Ioc 0 X, g i from
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hf X)) (hp _))).trans h
  induction X with
  | zero => simp
  | succ X ih =>
    have h₀ := mul_le_mul_of_nonneg_left (hg (X+1) (by omega))
      (sub_nonneg.mpr (hf (X+1)))
    rw [sum_Ioc_succ_top (Nat.zero_le X)] at h₀
    rw [sum_Ioc_succ_top (Nat.zero_le X),sum_Ioc_succ_top (Nat.zero_le X),
      sum_Ioc_succ_top (Nat.zero_le X)]
    push_cast at h₀ ⊢
    linarith only [ih,h₀]

theorem loss_harmonic (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, ∑ d ∈ Ioc 0 H, tripleLoss d^k / d ≤ C * (1 + log H) := by
  obtain ⟨C,hc,h⟩ := lossMoments_proof k
  refine ⟨C,hc,fun H ↦ ?_⟩
  simp_rw [div_eq_mul_inv]
  refine (partial_bound (g := fun i ↦ (i:ℝ)⁻¹) h ?_ (fun i ↦ by positivity) H).trans ?_
  · intro i hi
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : (0:ℝ) < i)
      (show (i:ℝ) ≤ ((i+1:ℕ):ℝ) by exact_mod_cast Nat.le_succ i)
  have he : Ioc 0 H = Icc 1 H := by ext; simp; omega
  rw [he]
  apply mul_le_mul_of_nonneg_left _ hc.le
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
    harmonic_le_one_add_log H

theorem loss_square (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H j : ℕ, 0 < j →
      ∑ d ∈ Ioc 0 H, tripleLoss d ^ k / (d:ℝ)^(j+1) ≤ C := by
  obtain ⟨C,hc,h⟩ := lossMoments_proof k
  have hs : Summable (fun i : ℕ ↦ 1 / (i:ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  refine ⟨C * (∑' i : ℕ, 1 / (i:ℝ)^2)+1,?_,fun H j hj ↦ ?_⟩
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hc.le (tsum_nonneg fun _ ↦ by positivity)) one_pos
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum (Ioc 0 H) (fun _ _ ↦ by positivity)) hc.le)
  refine le_trans ?_ (partial_bound (g := fun i ↦ 1/(i:ℝ)^2) h ?_ (fun i ↦ by positivity) H)
  · refine sum_le_sum fun i hi ↦ ?_
    rw [← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_left (pow_nonneg (loss_nonneg _) _) (by
      have := (mem_Ioc.mp hi).1; positivity) (pow_le_pow_right₀
        (by exact_mod_cast (mem_Ioc.mp hi).1) (by omega))
  · intro i hi
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
    omega

end RokickiConstant.MarkedMoments.Lag
