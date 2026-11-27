/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseRationalPhase

/-! # Sparse predecessors of two-sided binary tail limits -/

open Real

namespace RokickiConstant.CrossBase

theorem Bilateral.mono {s t : Set ℝ} {x : ℝ} (h : Bilateral s x) (hst : s ⊆ t) :
    Bilateral t x := by
  intro e he
  obtain ⟨⟨l, hl, hll, hlr⟩, ⟨r, hr, hrl, hrr⟩⟩ := h e he
  exact ⟨⟨l, hst hl, hll, hlr⟩, ⟨r, hst hr, hrl, hrr⟩⟩

theorem Bilateral.mem_closure {s : Set ℝ} {x : ℝ} (h : Bilateral s x) : x ∈ closure s := by
  apply Metric.mem_closure_iff.mpr
  intro e he
  obtain ⟨y, hy, hxy, hyx⟩ := (h e he).1
  exact ⟨y, hy, by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hyx)]; linarith⟩

private theorem signed_tail_eq {r : ℚ} {s : ℤ}
    (hr : rokickiConstant = r + s * rokickiConstantBase 4) (n : ℕ) :
    IntCongr (binaryTail rokickiDigit (2 * n))
      (2 ^ (2 * n) * r + s * expansionTail 4 rokickiDigit n) := by
  have h₁ := two_pow_mul_tsum_sub_binaryTail rokickiDigit_le_one (2 * n)
  have h₂ := pow_mul_tsum_sub_expansionTail (by decide : 2 ≤ 4)
    (fun j ↦ (rokickiDigit_le_one j).trans_lt (by decide : 1 < 4)) n
  change 2 ^ (2 * n) * rokickiConstant - _ = _ at h₁
  change 4 ^ n * rokickiConstantBase 4 - _ = _ at h₂
  let P (b l : ℕ) : ℤ := ∑ j ∈ Finset.range l, (rokickiDigit j : ℤ) * b ^ (l - 1 - j)
  refine ⟨s * P 4 n - P 2 (2 * n), ?_⟩
  dsimp [P]
  push_cast
  rw [hr, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] at h₁
  rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  linear_combination (s : ℝ) * h₂ - h₁

/-- Positive multiples of the phase period, indexing the sparse predecessors. -/
def positivePhase (H : ℕ) : Set ℕ := {n | H ≤ n ∧ H ∣ n}

private theorem affine_witnesses {r : ℚ} {s : ℤ} {H : ℕ} {c : ℝ}
    (hr : rokickiConstant = r + s * rokickiConstantBase 4)
    (hc : ∀ i : ℕ, H ∣ i → H ≤ i → IntCongr (2 ^ i * r) c) :
    phaseTails rokickiDigit (2 * H) H ⊆
      {z | ∃ m : ℤ, z - m ∈ (fun y : ℝ ↦ c + s * y) ''
        (expansionTail 4 rokickiDigit '' positivePhase H)} := by
  rintro z ⟨i, hi, ⟨k, hk⟩, t, rfl⟩
  let n := H * k
  have hin : i = 2 * n := by dsimp [n]; rw [hk]; ring
  have hn : n ∈ positivePhase H := by
    refine ⟨?_, ⟨k, rfl⟩⟩
    dsimp [n]
    by_cases hk' : k = 0
    · simp [hk'] at hk; omega
    · exact Nat.le_mul_of_pos_right H (Nat.pos_of_ne_zero hk')
  obtain ⟨v, hv⟩ := hc i (dvd_trans (dvd_mul_left _ _) ⟨k, hk⟩) hi
  obtain ⟨u, hu⟩ := signed_tail_eq hr n
  rw [← hin] at hu
  refine ⟨t + u + v, _, ⟨n, hn, rfl⟩, ?_⟩
  push_cast
  linarith

/-- Every bilateral point on the period grid has a strict interior sparse predecessor,
with both approaches among actual tails in the same phase. -/
theorem exists_bilateral_sparse_predecessor {r : ℚ} {s : ℤ} {H : ℕ} {c x : ℝ}
    (hs : s = 1 ∨ s = -1)
    (hr : rokickiConstant = r + s * rokickiConstantBase 4)
    (hc : ∀ i : ℕ, H ∣ i → H ≤ i → IntCongr (2 ^ i * r) c)
    (hx : ∃ a : ℤ, (2 ^ H - 1) * x = a)
    (hb : Bilateral (phaseTails rokickiDigit H H) x) :
    ∃ y : ℝ, y ∈ Set.Ioo 0 (1 / 3) ∧ IntCongr x (c + s * y) ∧
      Bilateral (expansionTail 4 rokickiDigit '' positivePhase H) y := by
  let S := expansionTail 4 rokickiDigit '' positivePhase H
  have hS {y : ℝ} (hy : y ∈ S) : y ∈ Set.Icc 0 (1 / 3) := by
    obtain ⟨n, -, rfl⟩ := hy
    have h := expansionTail_rokickiDigit_mem_Icc (by decide : 2 ≤ 4) n
    norm_num at h ⊢
    exact h
  have hb' := (bilateralPhaseRefinement_proof _ H H x rokickiDigit_le_one hx hb).mono
    (affine_witnesses hr hc)
  rcases hs with rfl | rfl
  · let T := (fun y : ℝ ↦ c + (1 : ℤ) * y) '' S
    have ht : T ⊆ Set.Icc c (c + 1 / 3) := by
      rintro _ ⟨y, hy, rfl⟩
      have ⟨hl, hu⟩ := hS hy
      constructor <;> push_cast <;> linarith
    obtain ⟨m, ⟨⟨hl, hu⟩, hm⟩, -⟩ := bilateralLift_proof T _ _ _ ht (by linarith) hb'
    refine ⟨x - m - c, ⟨by linarith, by linarith⟩, ⟨m, by push_cast; ring⟩, ?_⟩
    intro e he
    obtain ⟨⟨_, ⟨l, hls, rfl⟩, hll, hlr⟩, ⟨_, ⟨v, hvs, rfl⟩, hvl, hvr⟩⟩ := hm e he
    exact ⟨⟨l, hls, by push_cast at *; linarith, by push_cast at *; linarith⟩,
      ⟨v, hvs, by push_cast at *; linarith, by push_cast at *; linarith⟩⟩
  · let T := (fun y : ℝ ↦ c + (-1 : ℤ) * y) '' S
    have ht : T ⊆ Set.Icc (c - 1 / 3) c := by
      rintro _ ⟨y, hy, rfl⟩
      have ⟨hl, hu⟩ := hS hy
      constructor <;> push_cast <;> linarith
    obtain ⟨m, ⟨⟨hl, hu⟩, hm⟩, -⟩ := bilateralLift_proof T _ _ _ ht (by linarith) hb'
    refine ⟨c - (x - m), ⟨by linarith, by linarith⟩, ⟨m, by push_cast; ring⟩, ?_⟩
    intro e he
    obtain ⟨⟨_, ⟨l, hls, rfl⟩, hll, hlr⟩, ⟨_, ⟨v, hvs, rfl⟩, hvl, hvr⟩⟩ := hm e he
    exact ⟨⟨v, hvs, by push_cast at *; linarith, by push_cast at *; linarith⟩,
      ⟨l, hls, by push_cast at *; linarith, by push_cast at *; linarith⟩⟩

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.exists_bilateral_sparse_predecessor
