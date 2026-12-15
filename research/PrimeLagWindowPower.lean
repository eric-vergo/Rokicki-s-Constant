/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagForward
import research.PrimeLagEnergy

/-! # Higher moments over all windows in a shell -/

open Filter Finset Real
namespace RokickiConstant.MarkedMoments
namespace Lag

private def powerCost (r : ℕ) := (2*r)^r + 2^r * r.factorial

private theorem power_le (m r : ℕ) (hr : 0 < r) :
    m^r ≤ powerCost r * (m + m.choose r) := by
  rcases le_or_gt (2*r) m with hm|hm
  · have h := Nat.pow_le_pow_left (by omega : m ≤ 2 * (m+1-r)) r
    rw [mul_pow] at h
    have hh := m.pow_sub_le_descFactorial r
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hh
    refine (h.trans (Nat.mul_le_mul_left _ hh)).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  · rcases Nat.eq_zero_or_pos m with rfl|h
    · simp [hr.ne']
    exact (Nat.pow_le_pow_left hm.le r).trans
      ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by omega)))

private theorem window_choose {n H x : ℕ} (k : ℕ) (s : Finset ℕ) (hs : s ⊆ window n H x) :
    s.card.choose (k+1) ≤ ∑ i ∈ s, (ahead i H).choose k := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s.Nonempty
    · let i := s.min' he
      have hi : i ∈ s := min'_mem _ _
      have h := ih (s.erase i) (erase_ssubset hi) ((erase_subset i s).trans hs)
      have ht := ahead_card hs hi (fun j hj ↦ min'_le _ j hj)
      rw [← card_erase_add_one hi,Nat.choose_succ_succ',← add_sum_erase _ _ hi]
      exact Nat.add_le_add (Nat.choose_le_choose _ ht) h
    · simp [not_nonempty_iff_eq_empty.mp he]

private theorem window_power (n H k x : ℕ) :
    ((window n H x).card : ℝ)^(k+1) ≤ (powerCost (k+1) : ℝ) *
      ∑ i ∈ Ico n (2*n), if i ∈ window n H x then 1 + ((ahead i H).choose k : ℝ) else 0 := by
  let s := window n H x
  rw [← sum_filter, show (Ico n (2*n)).filter (fun i ↦ i ∈ window n H x) = s by
    ext i
    simp only [s,window,mem_filter,and_self_left],sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  have h := (power_le s.card (k+1) (by omega)).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (window_choose k s (Subset.refl _)) _))
  exact_mod_cast h

theorem power_sum (n H k : ℕ) :
    ∑ x ∈ range (oddPrime (2*n) + H), ((window n H x).card : ℝ)^(k+1) ≤
      (powerCost (k+1) : ℝ) * (H * ((n:ℝ) + ∑ i ∈ Ico n (2*n), ((ahead i H).choose k : ℝ))) := by
  refine (sum_le_sum fun x _ ↦ window_power n H k x).trans_eq ?_
  rw [← mul_sum,sum_comm]
  have he (i : ℕ) (hi : i ∈ Ico n (2*n)) := pulse_sum n H i hi (1 + ((ahead i H).choose k : ℝ))
  rw [sum_congr rfl he,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico,
    show 2*n-n=n by omega,mul_one]

end Lag
open Lag

theorem windowMoments_proof : windowMoments := by
  intro k hk
  obtain ⟨C,hC,h⟩ := forwardMoments_proof k hk
  have hp : 0 < powerCost (k+1) := by
    unfold powerCost
    exact Nat.add_pos_right _ (Nat.mul_pos (by positivity) (Nat.factorial_pos _))
  refine ⟨powerCost (k+1) * (1 + C*257^k),by positivity,?_⟩
  filter_upwards [h,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hn hl d hd
  let H := lagWidth n d
  have hl' : 0 < log n := lt_of_lt_of_le zero_lt_one hl
  have h₁ : (∑ i ∈ Ico n (2*n), ((ahead i H).choose k : ℝ)) ≤
      C * n * (257 * (d:ℝ)^2)^k := by
    apply le_of_mul_le_mul_right _ (pow_pos hl' k)
    rw [mul_assoc (C*(n:ℝ)),← mul_pow]
    exact (hn H).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (width_bounds hl hd).2 _) (by positivity))
  have h₂ : (n:ℝ) ≤ n * (d:ℝ)^(2*k) := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (one_le_pow₀ (by exact_mod_cast hd))
  refine (power_sum n H k).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h₂ h₁)
    (Nat.cast_nonneg (α:=ℝ) H)) (Nat.cast_nonneg _)).trans_eq ?_
  rw [mul_pow,← pow_mul]
  unfold H
  ring

end RokickiConstant.MarkedMoments
#print axioms RokickiConstant.MarkedMoments.windowMoments_proof
