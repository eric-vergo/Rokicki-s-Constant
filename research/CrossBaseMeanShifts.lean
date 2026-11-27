/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseOddSlopes
import research.CrossBaseShiftedSlopes

/-! # Transfer of positive-mean slope statements under digit shifts -/

open Filter Topology

namespace RokickiConstant.CrossBase

/-- The limiting digit mean does not change when a finite prefix is removed. -/
theorem digitMean_shift_iff {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) (n : ℕ) {δ : ℝ} :
    Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N, (d (n + j) : ℝ)) / N) atTop (𝓝 δ) ↔
    Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N, (d j : ℝ)) / N) atTop (𝓝 δ) := by
  let A (t N : ℕ) := ∑ j ∈ Finset.range N, (d (t + j) : ℝ)
  have bound (t : ℕ) : A t n ∈ Set.Icc 0 (n : ℝ) := by
    constructor
    · exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    · calc
        A t n ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by exact_mod_cast hd _
        _ = n := by simp
  have eqn (N : ℕ) : A n N - A 0 N = A N n - A 0 n := by
    have h := congrArg (fun m ↦ ∑ j ∈ Finset.range m, (d j : ℝ)) (Nat.add_comm n N)
    rw [Finset.sum_range_add, Finset.sum_range_add] at h
    dsimp [A]
    simp only [Nat.zero_add]
    linarith only [h]
  have small : Tendsto (fun N : ℕ ↦ A n N / N - A 0 N / N) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_div_atTop_nhds_zero_nat (n : ℝ))
    filter_upwards with N
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), eqn]
    exact div_le_div_of_nonneg_right (abs_le.mpr
      ⟨by linarith [(bound N).1, (bound 0).2], by linarith [(bound N).2, (bound 0).1]⟩)
      (Nat.cast_nonneg N)
  change Tendsto (fun N : ℕ ↦ A n N / N) atTop (𝓝 δ) ↔ _
  have hA (N : ℕ) : A 0 N = ∑ j ∈ Finset.range N, (d j : ℝ) := by simp [A]
  simp_rw [← hA]
  constructor
  · intro h
    simpa only [sub_zero, sub_sub_cancel] using h.sub small
  · intro h
    simpa only [zero_add, sub_add_cancel] using small.add h

/-- The signed exponent transfer for a word of positive limiting mean, given the
fixed multiplier statement at that mean. -/
theorem signedSlope_of_meanFixed {k m : ℕ} (hk : 2 ≤ k) {δ : ℝ}
    (h : ∀ f : ℕ → ℕ, (∀ j, f j ≤ 1) → (∀ L, ∃ n, ∀ j < L, f (n + j) = 0) →
      Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N, (f j : ℝ)) / N) atTop (𝓝 δ) →
      Irrational (binaryTail f 0 + m * expansionTail (2 ^ k) f 0) ∧
      Irrational (binaryTail f 0 - m * expansionTail (2 ^ k) f 0))
    {d : ℕ → ℕ} (hd : ∀ j, d j ≤ 1) (h₀ : ∀ L, ∃ n, ∀ j < L, d (n + j) = 0)
    (hδ : Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range N, (d j : ℝ)) / N) atTop (𝓝 δ))
    {v : ℤ} (hv : (↑(k - 1) : ℤ) ∣ v) :
    Irrational (binaryTail d 0 + (2 : ℝ) ^ v * (m * expansionTail (2 ^ k) d 0)) ∧
    Irrational (binaryTail d 0 - (2 : ℝ) ^ v * (m * expansionTail (2 ^ k) d 0)) := by
  obtain ⟨t, rfl⟩ := hv
  cases t with
  | ofNat n =>
    have he : (↑(k - 1) : ℤ) * Int.ofNat n = ↑((k - 1) * n) := by simp
    rw [he, zpow_natCast]
    exact irrational_after_shift hk hd n (h _ (fun j ↦ hd _) (runs_shift h₀ n)
      ((digitMean_shift_iff hd n).2 hδ))
  | negSucc t =>
    let n := t + 1
    have he : (↑(k - 1) : ℤ) * Int.negSucc t = -(↑((k - 1) * n) : ℤ) := by
      dsimp [n]; rw [Int.negSucc_eq]; ring
    rw [he, zpow_neg, zpow_natCast]
    apply irrational_after_padding hk hd n
    let f (j : ℕ) := if n ≤ j then d (j - n) else 0
    have hf (j : ℕ) : f j ≤ 1 := by dsimp [f]; split <;> first | exact hd _ | omega
    exact h f hf (runs_padding h₀ n) ((digitMean_shift_iff hf n).1 (by simpa [f] using hδ))

end RokickiConstant.CrossBase
