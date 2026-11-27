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

/-- A signed relation gives an exact circle congruence after removing aligned prefixes. -/
theorem signed_tail_eq {d : ℕ → ℕ} {k : ℕ} {r : ℚ} {s : ℤ}
    (hd : ∀ j, d j ≤ 1) (hb : 2 ≤ 2 ^ k)
    (hr : binaryTail d 0 = r + s * expansionTail (2 ^ k) d 0) (n : ℕ) :
    IntCongr (binaryTail d (k * n))
      (2 ^ (k * n) * r + s * expansionTail (2 ^ k) d n) := by
  have h₁ := two_pow_mul_tsum_sub_binaryTail hd (k * n)
  have h₂ := pow_mul_tsum_sub_expansionTail hb (fun j ↦ (hd j).trans_lt hb) n
  rw [← binaryTail_zero, hr, pow_mul] at h₁
  rw [← expansionTail_zero] at h₂
  let P (b l : ℕ) : ℤ := ∑ j ∈ Finset.range l, (d j : ℤ) * b ^ (l - 1 - j)
  refine ⟨s * P (2 ^ k) n - P 2 (k * n), ?_⟩
  dsimp [P]
  push_cast at *
  rw [pow_mul]
  linear_combination (s : ℝ) * h₂ - h₁

/-- Positive multiples of the phase period, indexing the sparse predecessors. -/
def positivePhase (H : ℕ) : Set ℕ := {n | H ≤ n ∧ H ∣ n}

/-- At aligned indices, the tail relation places the binary witnesses in integer translates
of the affine sparse image. -/
theorem affine_witnesses {d : ℕ → ℕ} {k : ℕ} {r : ℚ} {s : ℤ} {H : ℕ} {c : ℝ}
    (hd : ∀ j, d j ≤ 1) (hb : 2 ≤ 2 ^ k) (hr : binaryTail d 0 = r + s * expansionTail (2 ^ k) d 0)
    (hc : ∀ i : ℕ, H ∣ i → H ≤ i → IntCongr (2 ^ i * r) c) :
    phaseTails d (k * H) H ⊆
      {z | ∃ m : ℤ, z - m ∈ (fun y : ℝ ↦ c + s * y) ''
        (expansionTail (2 ^ k) d '' positivePhase H)} := by
  rintro z ⟨i, hi, ⟨j, hj⟩, t, rfl⟩
  let n := H * j
  have hin : i = k * n := by dsimp [n]; rw [hj]; ring
  have hn : n ∈ positivePhase H := by
    refine ⟨?_, ⟨j, rfl⟩⟩
    dsimp [n]
    by_cases hj' : j = 0
    · simp [hj'] at hj; omega
    · exact Nat.le_mul_of_pos_right H (Nat.pos_of_ne_zero hj')
  obtain ⟨v, hv⟩ := hc i (dvd_trans (dvd_mul_left _ _) ⟨j, hj⟩) hi
  obtain ⟨u, hu⟩ := signed_tail_eq hd hb hr n
  rw [← hin] at hu
  refine ⟨t + u + v, _, ⟨n, hn, rfl⟩, ?_⟩
  push_cast
  linarith

/-- Every bilateral point on the period grid has a strict interior sparse predecessor,
with both approaches among actual tails in the same phase. -/
theorem exists_bilateral_sparse_predecessor_of_digits {d : ℕ → ℕ} {k : ℕ} {r : ℚ}
    {s : ℤ} {H : ℕ} {c x : ℝ} (hd : ∀ i, d i ≤ 1) (hk : 2 ≤ k) (hs : s = 1 ∨ s = -1)
    (hr : binaryTail d 0 = r + s * expansionTail (2 ^ k) d 0)
    (hc : ∀ i : ℕ, H ∣ i → H ≤ i → IntCongr (2 ^ i * r) c)
    (hx : ∃ a : ℤ, (2 ^ H - 1) * x = a) (hb : Bilateral (phaseTails d H H) x) :
    ∃ y : ℝ, y ∈ Set.Ioo 0 (1 / 3) ∧ IntCongr x (c + s * y) ∧
      Bilateral (expansionTail (2 ^ k) d '' positivePhase H) y := by
  let S := expansionTail (2 ^ k) d '' positivePhase H
  have hb₀ : 4 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hS {y : ℝ} (hy : y ∈ S) : y ∈ Set.Icc 0 (1 / 3) := by
    obtain ⟨n, -, rfl⟩ := hy
    obtain ⟨h₁, h₂⟩ := expansionTail_binary_mem_Icc (by omega : 2 ≤ 2 ^ k) hd n
    refine ⟨h₁, h₂.trans (one_div_le_one_div_of_le (by norm_num) ?_)⟩
    have : (4 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hb₀
    linarith
  have hb' := (bilateral_phase_refinement (by omega : 0 < k) hd hx hb).mono
    (affine_witnesses hd (by omega) hr hc)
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

/-- The sparse predecessor theorem specialized to the original prime digits in base four. -/
theorem exists_bilateral_sparse_predecessor {r : ℚ} {s : ℤ} {H : ℕ} {c x : ℝ}
    (hs : s = 1 ∨ s = -1) (hr : rokickiConstant = r + s * rokickiConstantBase 4)
    (hc : ∀ i : ℕ, H ∣ i → H ≤ i → IntCongr (2 ^ i * r) c)
    (hx : ∃ a : ℤ, (2 ^ H - 1) * x = a)
    (hb : Bilateral (phaseTails rokickiDigit H H) x) :
    ∃ y : ℝ, y ∈ Set.Ioo 0 (1 / 3) ∧ IntCongr x (c + s * y) ∧
      Bilateral (expansionTail 4 rokickiDigit '' positivePhase H) y :=
  exists_bilateral_sparse_predecessor_of_digits (k := 2) rokickiDigit_le_one (by decide) hs
    (by simpa [binaryTail_zero, expansionTail_zero, rokickiConstant, rokickiConstantBase] using hr)
    hc hx hb

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.exists_bilateral_sparse_predecessor
