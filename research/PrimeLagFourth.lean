/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagFourthTargets

/-! # A fourth-moment bound implies a cubic inequality for the number of matches -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag

private theorem weighted_sq (s : Finset ℕ) (F T : ℕ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (∑ x ∈ s, F x * T x)^2 ≤ (∑ x ∈ s, F x) * ∑ x ∈ s, F x * T x ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun x ↦ √(F x)) (fun x ↦ √(F x) * T x)
  have h₁ (x) : √(F x) * (√(F x) * T x) = F x * T x := by
    rw [← mul_assoc,Real.mul_self_sqrt (hF x)]
  have h₂ (x) : (√(F x) * T x)^2 = F x * T x ^ 2 := by
    rw [mul_pow,Real.sq_sqrt (hF x)]
  simp_rw [h₁,h₂,Real.sq_sqrt (hF _)] at h
  exact h

theorem weighted_fourth (s : Finset ℕ) (F T : ℕ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (∑ x ∈ s, F x * |T x|)^4 ≤ (∑ x ∈ s, F x)^3 * ∑ x ∈ s, F x * T x ^ 4 := by
  have h := weighted_sq s F (fun x ↦ |T x|) hF
  simp only [sq_abs] at h
  have h' := weighted_sq s F (fun x ↦ T x ^ 2) hF
  rw [show 4 = 2*2 by decide, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left h' (sq_nonneg _)).trans_eq ?_
  simp_rw [← pow_mul]
  ring

theorem four_bound (n H d : ℕ) (T : ℕ → ℝ) :
    projection n H T ≤ ((oddPrime (2*n):ℝ) + H) * d^2 +
      2 * ∑ x ∈ range (oddPrime (2*n) + H), charge n H d x * |T x| := by
  rw [show ((oddPrime (2*n):ℝ) + H) * d^2 = ∑ _x ∈ range (oddPrime (2*n) + H), (d:ℝ)^2 by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add],mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  have h := (le_abs_self (shellLead n H x * T x)).trans ((abs_mul ..).trans_le
    (mul_le_mul_of_nonneg_right (lead_bound n H d x) (abs_nonneg _)))
  have hv := sq_nonneg ((d:ℝ) - |T x|)
  rw [sub_sq,sq_abs] at hv
  linarith only [h,hv]

theorem fourthTransferLaw_proof : fourthTransferLaw := by
  intro n H d T κ C hk hC hh hn hb hp hm
  have hs : κ * H * n / 4 ≤
      ∑ x ∈ range (oddPrime (2*n) + H), charge n H d x * |T x| := by
    linarith only [hb,hp,four_bound n H d T]
  have h := weighted_fourth (range (oddPrime (2*n) + H)) (charge n H d) T
    (fun _ ↦ by unfold charge; positivity)
  rw [charge_sum] at h
  have hv : ∑ x ∈ range (oddPrime (2*n) + H), charge n H d x * T x^4 ≤
      weightedFourth n H T :=
    sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (charge_le n H d x) (by positivity)
  have hu := (pow_le_pow_left₀ (by positivity) hs 4).trans
    (h.trans (mul_le_mul_of_nonneg_left (hv.trans hm) (by positivity)))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < H^4 * (n:ℝ) by positivity)
  linarith only [hu]

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.fourthTransferLaw_proof
