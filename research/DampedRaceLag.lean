/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DuplicateRaceTransfer

/-! # Long index lags are single gap products -/

open Real Finset Filter Topology
open scoped symmDiff
namespace RokickiConstant.DampedRace
open GapWords MarkedMoments

/-- The smallest marked position survives the successive symmetric differences. -/
theorem lag_product {J : Finset ℕ} (hj : J.Nonempty) (k : ℕ) :
    ∃ I : Finset ℕ, I.Nonempty ∧
      ∀ m, marked J m * marked J (m+(k+1)) = character (delta digits) I m := by
  let j := J.min' hj
  suffices ∃ I : Finset ℕ, j ∈ I ∧ (∀ i ∈ I, j ≤ i) ∧
      ∀ m, marked J m * marked J (m+(k+1)) = character (delta digits) I m by
    obtain ⟨I,hi,_,he⟩ := this
    exact ⟨I,⟨j,hi⟩,he⟩
  induction k with
  | zero => exact ⟨J,min'_mem _ _,fun i hi ↦ min'_le _ _ hi,adjacent J⟩
  | succ k ih =>
    obtain ⟨I,_,hi,he⟩ := ih
    have hs (i) (h : i ∈ shift I 1) : j < i := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact lt_of_le_of_lt (hi a ha) (by omega)
    refine ⟨J ∆ shift I 1, mem_symmDiff.mpr (.inl ⟨min'_mem _ _,
      fun h ↦ (lt_irrefl _ (hs _ h))⟩), ?_, ?_⟩
    · intro i h
      rcases mem_symmDiff.mp h with h | h
      · exact min'_le _ _ h.1
      · exact (hs i h.1).le
    intro m
    have ht : marked J (m+1) ^ 2 = 1 := by rw [← sq_abs, abs_marked, one_pow]
    rw [← adjacent, ← marker_mul, ← marker_mul, ← marker_shift, ← marker_shift]
    calc
      _ = (marked J m * marked J (m+1)) * character (delta digits) I (m+1) := by
        rw [← he, show m+1+(k+1) = m+(k+1+1) by omega]
        linear_combination -marked J m * marked J (m+(k+1+1)) * ht
      _ = _ := by rw [← adjacent I]; ring

theorem lag_bound (f : ℕ → ℝ) (hf : ∀ m, |f m| = 1) (H N k : ℕ) :
    |(∑ m ∈ range (N-(k+1)), (overlap H m (m+(k+1)) : ℝ) *
      (f m * f (m+(k+1)))) / (H * (N:ℝ))| ≤ 1 := by
  by_cases h : H * (N:ℝ) = 0
  · rw [h, div_zero, abs_zero]
    norm_num
  rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ H*N), div_le_iff₀
    (lt_of_le_of_ne (by positivity) (Ne.symm h)), one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, hf, Nat.abs_cast, mul_one]
  have ht := sum_le_sum (s := range (N-(k+1))) (fun m _ ↦
    show (overlap H m (m+(k+1)) : ℝ) ≤ H from Nat.cast_le.mpr (Nat.sub_le _ _))
  rw [sum_const, card_range, nsmul_eq_mul, mul_comm] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity))

theorem lag_close {J I : Finset ℕ} (k : ℕ)
    (h : ∀ m, marked J m * marked J (m+(k+1)) = character (delta digits) I m)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, |bias (delta digits) I N - lag J N k| < ε := by
  have ht := ((tendsto_const_div_atTop_nhds_zero_nat (32 * (k+1:ℕ) : ℝ)).comp log_steps).add
    (tendsto_const_div_atTop_nhds_zero_nat ((k+1 : ℕ) : ℝ))
  rw [zero_add] at ht
  filter_upwards [guard_le, eventually_ge_atTop (k+1), ht.eventually (gt_mem_nhds he)]
    with N hg hn hl
  have hw := remove_weight (character (delta digits) I) (fun m ↦ (abs_character _ _ _).le) hn
    (Nat.succ_pos (Nat.log 2 N)) (by omega) hg
  simp only [bias,lag,h,pow_two]
  exact hw.trans_lt hl

end RokickiConstant.DampedRace

#print axioms RokickiConstant.DampedRace.lag_product
#print axioms RokickiConstant.DampedRace.lag_close
