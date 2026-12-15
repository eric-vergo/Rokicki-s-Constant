/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseEscapeSign

/-! # From either constant seed to every depth of the three-branch orbit -/

open Finset

namespace RokickiConstant.CrossBase.Escape

private def Excess (p : ℕ) (w : ℕ → ℕ) : Prop :=
  |(∑ i ∈ range (2 * p), (w i : ℤ)) - p| = 1

private def Correct (p : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ a ≤ 1, ∀ s : ℤ, s = 1 ∨ s = -1 →
    (∀ i, diff w a s i ≠ 0) ∧
    |(∑ i ∈ range (2 * p), delta w a s i) +
      2 * (∑ i ∈ range (2 * p), borrow w a s i) - 2 * p| = 1

private structure Ready (j : ℕ) (w : ℕ → ℕ) : Prop where
  period : Function.Periodic w (2 * 6 ^ j)
  excess : Excess (6 ^ j) w
  correct : Correct (6 ^ j) w
  aligned : ∀ a ≤ 1, ∃ n, ∀ i < 2 ^ j, w (n + i) = phase a (n + i)
  constant : ∃ n, ∀ i < 2 ^ j, w (n + i) = w n
  alternate : 0 < j → ∀ a ≤ 1, ∃ n, ∀ i < 2 ^ j, w (2 * n + i) = phase a i

private theorem delta_count {p : ℕ} {w : ℕ → ℕ} (he : Excess p w)
    {a : ℕ} (ha : a ≤ 1) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    |∑ i ∈ range (2 * p), delta w a s i| = 1 := by
  have hp : (∑ i ∈ range (2 * p), (phase a i : ℤ)) = p := by
    rw [sum_even_odd]
    have h (i : ℕ) : (phase a (2 * i) : ℤ) + phase a (2 * i + 1) = 1 := by
      rw [phase_even _ _ ha, phase_odd _ _ ha]
      omega
    simp [h]
  unfold delta
  rw [← mul_sum, sum_sub_distrib, hp, abs_mul]
  rcases hs with rfl | rfl <;> simpa [Excess] using he

private theorem input_of_ready {w : ℕ → ℕ} {j : ℕ} (hr : Ready j w)
    {a : ℕ} (ha : a ≤ 1) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Input (2 * 6 ^ j) (delta w a s) (borrow w a s) := by
  have hp (i : ℕ) : phase a (i + 2 * 6 ^ j) = phase a i := by unfold phase; omega
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold delta
    rw [hr.period, hp]
  · intro i
    have htail {v : ℕ → ℕ} (hv : Function.Periodic v (2 * 6 ^ j)) :
        expansionTail 4 v (i + 2 * 6 ^ j) = expansionTail 4 v i := by
      apply tsum_congr
      intro k
      rw [Nat.add_right_comm, hv]
    unfold borrow diff
    rw [htail hr.period, htail hp]
  · have h := delta_count hr.excess ha hs
    rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp h with h | h <;> rw [h] <;> decide

private theorem seed_correct {w : ℕ → ℕ} (hw : ∀ i, w i ≤ 1) {c : ℕ}
    (hc : ∀ i, w i = c) : Correct 1 w := by
  intro a ha s hs
  have h₀ := hw 0
  rw [hc] at h₀
  have hbin (i : ℕ) : binaryTail w i = c := by
    interval_cases c
    · simpa using (binaryTail_eq_zero_iff hw).mpr (fun j ↦ hc (i + j))
    · simpa using (binaryTail_eq_one_iff hw).mpr (fun j ↦ hc (i + j))
  have hneg (i : ℕ) : diff w a s i ≠ 0 ∧
      borrow w a s i = (if s = 1 then 1 - (c : ℤ) else c) := by
    have hp : (phase a i : ℝ) ≤ 1 := by exact_mod_cast phase_bit a i
    interval_cases c
    · have h := (diff_sign hw a i).1 (by
        rw [hbin]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) (phase a i)])
      rcases hs with rfl | rfl <;> unfold borrow diff <;>
        norm_num [h, sub_ne_zero.mpr h.ne, sub_ne_zero.mpr h.ne', h.le]
    · have h := (diff_sign hw a i).2 (by rw [hbin]; push_cast; linarith)
      rcases hs with rfl | rfl <;> unfold borrow diff <;>
        norm_num [h, sub_ne_zero.mpr h.ne, sub_ne_zero.mpr h.ne', h.le, not_lt.mpr h.le]
  refine ⟨fun i ↦ (hneg i).1, ?_⟩
  norm_num [sum_range_succ, delta, hc, (hneg 0).2, (hneg 1).2]
  rcases hs with rfl | rfl <;> interval_cases c <;> interval_cases a <;> norm_num [phase]

private theorem ready_seed {w : ℕ → ℕ} (hw : ∀ i, w i ≤ 1) {c : ℕ}
    (hc : ∀ i, w i = c) : Ready 0 w := by
  have h₀ := hw 0
  rw [hc] at h₀
  refine ⟨fun i ↦ by rw [hc, hc], ?_, by simpa using seed_correct hw hc, ?_, ?_, by omega⟩
  · interval_cases c <;> norm_num [Excess, sum_range_succ, hc]
  · intro a ha
    refine ⟨a + c, ?_⟩
    intro i hi
    rw [hc]
    unfold phase
    omega
  · exact ⟨0, fun i _ ↦ by rw [hc, hc]⟩

private theorem next_blocks {w u : ℕ → ℕ} {j a : ℕ} {s : ℤ} {K L : ℕ → ℤ}
    (hw : ∀ i, w i ≤ 1) (hr : Ready j w) (ha : a ≤ 1)
    (hi : Input (2 * 6 ^ j) (delta w a s) (borrow w a s))
    (hd : Division (delta w a s) (borrow w a s) K L (fun i ↦ u i)) :
    (∃ n, ∀ i < 2 ^ (j + 1), u (n + i) = u n) ∧
      ∀ b ≤ 1, ∃ n, ∀ i < 2 ^ (j + 1), u (2 * n + i) = phase b i := by
  obtain ⟨n, hn⟩ := hr.aligned a ha
  have hz (i : ℕ) (hi : i < 2 ^ j) : delta w a s (n + i) = 0 := by
    simp [delta, hn i hi]
  let b := borrow w a s n
  have hb : b = 0 ∨ b = 1 := by unfold b borrow; split <;> simp
  have hB (i : ℕ) (hi : i ≤ 2 ^ j) : borrow w a s (n + i) = b := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← ih (by omega)]
      unfold borrow
      rw [← Nat.add_assoc, diff_step hw, hz i hi]
      push_cast
      split_ifs <;> first | rfl | exfalso; linarith
  have h := escapeRunTransport_proof _ _ _ _ _ _ hi hd n _ b hb hz hB
  constructor
  · obtain ⟨k, -, hk⟩ := h b b (.inr (.inr ⟨rfl, rfl⟩))
    let z := n + k * (2 * 6 ^ j)
    have h₀ : (u (2 * z) : ℤ) = b := by simpa [z] using (hk 0 (by positivity)).1
    refine ⟨2 * z, ?_⟩
    intro i hi
    rw [pow_succ] at hi
    obtain ⟨he, ho⟩ := hk (i / 2) (by omega)
    apply Int.ofNat_inj.mp
    rw [h₀]
    rcases (show 2 * z + i = 2 * (z + i / 2) ∨ 2 * z + i = 2 * (z + i / 2) + 1 by omega)
      with h | h
    · rw [h]; exact he
    · rw [h]; exact ho
  · intro d hd'
    obtain ⟨k, -, hk⟩ := h d (1 - (d : ℤ)) (by omega)
    let z := n + k * (2 * 6 ^ j)
    refine ⟨z, ?_⟩
    intro i hi
    rw [pow_succ] at hi
    obtain ⟨he, ho⟩ := hk (i / 2) (by omega)
    rcases (show i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 by omega) with h | h
    · rw [h, phase_even _ _ hd', ← Nat.mul_add]
      exact_mod_cast he
    · rw [h, phase_odd _ _ hd', ← Nat.add_assoc, ← Nat.mul_add]
      dsimp [z]
      omega

private theorem step_ready {w u : ℕ → ℕ} {j : ℕ} (hw : ∀ i, w i ≤ 1)
    (hu : ∀ i, u i ≤ 1) (hr : Ready j w) (he : Lift w u) : Ready (j + 1) u := by
  obtain ⟨a, s, ha, hs, hh⟩ := he
  obtain ⟨hn, hc⟩ := hr.correct a ha s hs
  obtain ⟨K, L, hd, hb⟩ := division_of_lift hw hu hs hn hh
  have hi := input_of_ready hr ha hs
  obtain ⟨hp, hE, -⟩ := escapeCounts_proof _ _ _ _ _ _ hi hd
  obtain ⟨hconst, halt⟩ := next_blocks hw hr ha hi hd
  have hpow : 2 * 6 ^ (j + 1) = 6 * (2 * 6 ^ j) := by ring
  have hper : Function.Periodic u (2 * 6 ^ (j + 1)) := by
    rw [hpow]
    intro i
    exact Int.ofNat_inj.mp (hp i)
  have hexc : Excess (6 ^ (j + 1)) u := by
    unfold Excess
    rw [hpow]
    push_cast at hE ⊢
    rw [show (6 : ℤ) ^ (j + 1) = 3 * (2 * 6 ^ j) by ring, hE]
    push_cast at hc
    exact hc
  refine ⟨hper, hexc, ?_, ?_, hconst, fun _ ↦ halt⟩
  · intro b hb' t ht
    obtain ⟨hn', hsum⟩ := balanced_of_brackets hu hi hd hb hb' ht
    refine ⟨hn', ?_⟩
    rw [hpow, hsum]
    have hd' := delta_count hexc hb' ht
    rw [hpow] at hd'
    push_cast
    rw [show (6 : ℤ) ^ (j + 1) = 3 * (2 * 6 ^ j) by ring, add_sub_cancel_right]
    exact hd'
  · intro b hb'
    obtain ⟨n, h⟩ := halt b hb'
    exact ⟨2 * n, fun i hi ↦ (h i hi).trans (by unfold phase; omega)⟩

/-- All finite-depth conclusions hold simultaneously for every chain of real
lifts, with arbitrary sign and phase and any of the three choices at each step. -/
theorem periodicEscapeOrbit_proof : periodicEscapeOrbit := by
  intro W hw hseed hstep j
  have hr (k : ℕ) : Ready k (W k) := by
    induction k with
    | zero =>
      obtain ⟨_, hc⟩ := hseed
      exact ready_seed (hw 0) hc
    | succ k ih => exact step_ready (hw k) (hw (k + 1)) ih (hstep k)
  have h := hr j
  exact ⟨h.period, by simpa [Excess] using h.excess, h.constant, h.alternate⟩

end RokickiConstant.CrossBase.Escape

#print axioms RokickiConstant.CrossBase.Escape.periodicEscapeOrbit_proof
