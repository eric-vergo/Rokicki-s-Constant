/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagTerms
import research.PrimeLagReindex
import research.PrimeTripleSupport

/-! # Main term bounds over all pairs of squarefree test moduli -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag
open PrimeTupleSelberg

theorem gcdWeight_nonneg (k j a n : ℕ) : 0 ≤ gcdWeight k j a n := by
  have h := loss_nonneg n
  unfold gcdWeight
  positivity

theorem visibleWeight_nonneg (k H n : ℕ) : 0 ≤ visibleWeight k H n := by
  have h := loss_nonneg n
  have h' := visible_nonneg H n
  unfold visibleWeight
  positivity

private theorem diag (R a : ℕ) :
    |mainPair R a a| ≤ (∑ t ∈ Ioc 0 R, tripleLoss t^4 / t) *
      (∑ x ∈ Ioc 0 R, gcdWeight 4 1 a x) * (∑ y ∈ Ioc 0 R, gcdWeight 4 1 a y) *
        (∑ z ∈ Ioc 0 R, gcdWeight 6 2 a z) := by
  refine le_trans ?_ (separate R (fun t u v ↦ |unitTerm a a 0 t u v|)
    (fun t ↦ tripleLoss t^4/t) (gcdWeight 4 1 a) (gcdWeight 4 1 a) (gcdWeight 6 2 a)
    (fun _ ↦ by positivity) (gcdWeight_nonneg _ _ _) (gcdWeight_nonneg _ _ _) (gcdWeight_nonneg _ _ _)
    (fun t u v ↦ diagonalTermLaw_proof t u v a))
  unfold mainPair
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun r hr ↦
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun s hs ↦ ?_))
  rw [unitProductLaw_proof a a _ (compatible_dist _ _) r s (mem_filter.mp hr).2
    (mem_filter.mp hs).2,Nat.dist_self]
  exact abs_sum_le_sum_abs ..

private theorem off (R a H : ℕ) (ha : 0 < a) (hh : a ≤ H) :
    |∑ b ∈ (Ioc 0 H).erase a, turnRe b * mainPair R a b| ≤
      (∑ t ∈ Ioc 0 R, 5 * visibleWeight 6 H t) *
      (∑ x ∈ Ioc 0 R, gcdWeight 4 1 a x) * (∑ y ∈ Ioc 0 R, visibleWeight 4 H y) *
        (∑ z ∈ Ioc 0 R, gcdWeight 7 1 a z) := by
  refine le_trans ?_ (separate R (fun t u v ↦
      |∑ b ∈ (Ioc 0 H).erase a, turnRe b * unitTerm a b (Nat.dist a b) t u v|)
    (fun t ↦ 5 * visibleWeight 6 H t) (gcdWeight 4 1 a) (visibleWeight 4 H) (gcdWeight 7 1 a)
    (fun _ ↦ mul_nonneg (by norm_num) (visibleWeight_nonneg ..)) (gcdWeight_nonneg _ _ _)
    (visibleWeight_nonneg _ _) (gcdWeight_nonneg _ _ _)
    (fun t u v ht hu hv ↦ offDiagonalTermLaw_proof t u v a H ht hu hv ha hh))
  simp_rw [mainPair,mul_sum]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun r hr ↦ ?_)
  rw [sum_comm]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun s hs ↦ ?_)
  simp_rw [fun b ↦ unitProductLaw_proof a b _ (compatible_dist _ _) r s
    (mem_filter.mp hr).2 (mem_filter.mp hs).2,mul_sum]
  rw [sum_comm]
  exact abs_sum_le_sum_abs ..

theorem one_log_nonneg (n : ℕ) : 0 ≤ 1 + log n := by
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [h]
  exact add_nonneg zero_le_one (log_nonneg (by exact_mod_cast h))

theorem mainPairLaw_proof : mainPairLaw := by
  obtain ⟨A,hA,h₁⟩ := loss_harmonic 4
  obtain ⟨B,hB,h₂⟩ := gcdMassLaw_proof 4 1 one_pos
  obtain ⟨C,hC,h₃⟩ := gcdMassLaw_proof 6 2 (by decide)
  obtain ⟨D,hD,h₄⟩ := visibleMassLaw_proof 6
  obtain ⟨E,hE,h₅⟩ := visibleMassLaw_proof 4
  obtain ⟨F,hF,h₆⟩ := gcdMassLaw_proof 7 1 one_pos
  refine ⟨A*B*B*C + 5*D*B*E*F,by positivity,fun R H a ha hh ↦ ?_⟩
  have hl := loss_nonneg a
  have hR := one_log_nonneg R
  have hH := one_log_nonneg H
  have h₂' : ∑ n ∈ Ioc 0 R, gcdWeight 4 1 a n ≤ B * tripleLoss a ^ 5 := h₂ R a ha
  have h₃' : ∑ n ∈ Ioc 0 R, gcdWeight 6 2 a n ≤ C * tripleLoss a ^ 7 := h₃ R a ha
  have h₄' : ∑ n ∈ Ioc 0 R, visibleWeight 6 H n ≤ D * (1 + log H) := h₄ H R
  have h₅' : ∑ n ∈ Ioc 0 R, visibleWeight 4 H n ≤ E * (1 + log H) := h₅ H R
  have h₆' : ∑ n ∈ Ioc 0 R, gcdWeight 7 1 a n ≤ F * tripleLoss a ^ 8 := h₆ R a ha
  have hn (j k : ℕ) : 0 ≤ ∑ n ∈ Ioc 0 R, gcdWeight k j a n :=
    sum_nonneg fun _ _ ↦ gcdWeight_nonneg ..
  have hv (k : ℕ) : 0 ≤ ∑ n ∈ Ioc 0 R, visibleWeight k H n :=
    sum_nonneg fun _ _ ↦ visibleWeight_nonneg ..
  constructor
  · refine (diag R a).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hR) (by positivity))
    refine (mul_le_mul (mul_le_mul (mul_le_mul (h₁ R) h₂' (hn ..) (by positivity)) h₂'
      (hn ..) (by positivity)) h₃' (hn ..) (by positivity)).trans_eq ?_
    ring
  refine (off R a H ha hh).trans ?_
  rw [← mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)) (by positivity))
  refine (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₄'
    (show (0:ℝ) ≤ 5 by norm_num)) h₂' (hn ..) (by positivity)) h₅' (hv _) (by positivity))
    h₆' (hn ..) (by positivity)).trans ?_
  have hpow := pow_le_pow_right₀ (one_le_tripleLoss ha) (by decide : 13 ≤ 17)
  exact (show _ = 5*D*B*E*F*(1+log H)^2*tripleLoss a^13 by ring).trans_le
    (mul_le_mul_of_nonneg_left hpow (by positivity))

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.mainPairLaw_proof
