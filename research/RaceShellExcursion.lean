/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RaceShellExcursionTargets

/-! # A large shell mean square forces a large initial excess -/

open Filter Real Finset
namespace RokickiConstant.Stammer

open MarkedMoments

private theorem prefix_cutoff (n x t : ℕ) :
    ∃ k ≤ t, {i ∈ range t | oddPrime (n + i) ≤ x} = range k := by
  induction t with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ t ih =>
    by_cases h : oddPrime (n + t) ≤ x
    · refine ⟨_, le_rfl, filter_true_of_mem ?_⟩
      exact fun i hi ↦ (oddPrime_strictMono.monotone
        (Nat.add_le_add_left (Nat.le_of_lt_succ (mem_range.mp hi)) n)).trans h
    · obtain ⟨k, hk, he⟩ := ih
      exact ⟨k, by omega, by rw [range_add_one, filter_insert, ite_eq_right h, he]⟩

private theorem prefix_sum (n x : ℕ) :
    ∃ k ≤ n, (∑ i ∈ range n, if oddPrime (n + i) ≤ x then raceSign (n + i) else 0) =
      -excess n k := by
  obtain ⟨k, hk, he⟩ := prefix_cutoff n x n
  refine ⟨k, hk, ?_⟩
  rw [← sum_filter, he]
  have hd (i : ℕ) : raceSign i = 1 - 2 * (rokickiDigit i : ℝ) := by
    unfold raceSign rokickiDigit oddPrime
    split <;> norm_num
  simp_rw [hd]
  simp [excess, sum_sub_distrib, ← mul_sum]

theorem shellLead_eq (n H x : ℕ) :
    ∃ a ≤ n, ∃ b ≤ n, shellLead n H x = excess n a - excess n b := by
  obtain ⟨a, ha, he⟩ := prefix_sum n (x - H)
  obtain ⟨b, hb, hf⟩ := prefix_sum n x
  refine ⟨a, ha, b, hb, ?_⟩
  rw [← neg_sub_neg (excess n b) (excess n a), ← he, ← hf, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have hp := (prime_oddPrime (n + i)).pos
  simp only [mem_Ico]
  split_ifs <;> first | omega | ring

theorem shellExcursion_of_meanSquare (h : shellMeanSquare) : shellExcursion := by
  obtain ⟨c, hc, hs⟩ := h
  refine ⟨c, hc, ?_⟩
  filter_upwards [hs] with n hn
  obtain ⟨H, _, he⟩ := hn
  by_contra! hu
  apply he.not_ge
  unfold shellEnergy
  rw [← Nat.cast_add]
  refine le_trans (sum_le_card_nsmul _ _ ((2 * exp (c * sqrt (log n))) ^ 2) ?_) (by simp)
  intro x hx
  obtain ⟨a, ha, b, hb, heq⟩ := shellLead_eq n H x
  rw [heq, ← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (hu a ha) (hu b hb))

end RokickiConstant.Stammer
