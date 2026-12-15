/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseEscapeLift
import research.CrossBaseBilateralCompression

/-! # Comparing all lifted tails with both alternating phases -/

open Finset

namespace RokickiConstant.CrossBase.Escape

theorem phase_even (a i : ℕ) (ha : a ≤ 1) : phase a (2 * i) = a := by unfold phase; omega

theorem phase_odd (a i : ℕ) (ha : a ≤ 1) : phase a (2 * i + 1) = 1 - a := by
  unfold phase
  omega

private theorem phase_binary (a i : ℕ) :
    3 * binaryTail (phase a) i = 1 + phase a i := by
  have hp : binaryTail (phase a) (i + 1 + 1) = binaryTail (phase a) i := by
    apply tsum_congr
    intro j
    rw [show phase a (i + 1 + 1 + j) = phase a (i + j) by unfold phase; omega]
  have hs : (phase a i : ℝ) + phase a (i + 1) = 1 := by
    exact_mod_cast (show phase a i + phase a (i + 1) = 1 by unfold phase; omega)
  rw [binaryTail_succ (phase_bit a), binaryTail_succ (phase_bit a)] at hp
  linarith

private theorem sparse_of_binary_lt {u v : ℕ → ℕ} (hu : ∀ i, u i ≤ 1) (hv : ∀ i, v i ≤ 1)
    (hi : (∀ i, binaryTail u i ∈ Set.Ioo 0 1) ∨ (∀ i, binaryTail v i ∈ Set.Ioo 0 1))
    {n : ℕ} (h : binaryTail u n < binaryTail v n) :
    expansionTail 4 u n < expansionTail 4 v n := by
  by_contra! he
  rcases he.eq_or_lt with he | he
  · obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt
      (binaryTail v n - binaryTail u n)⁻¹ (by norm_num : (1 : ℝ) < 2)
    have ht := binaryTail_close_of_sparseTail_close (by decide : 3 ≤ 4) hu hv L n
      (by rw [he, sub_self, abs_zero]; positivity)
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h)] at ht
    exact hL.not_ge ((le_inv_comm₀ (sub_pos.mpr h) (by positivity)).mp ht)
  · exact h.not_ge (binaryTail_lt_of_sparseTail_lt (by decide) hv hu hi.symm he).le

private theorem phase_interior (a i : ℕ) : binaryTail (phase a) i ∈ Set.Ioo 0 1 := by
  have h := phase_binary a i
  have h₁ : (phase a i : ℝ) ≤ 1 := by exact_mod_cast phase_bit a i
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (phase a i)]

/-- Two strict binary comparisons give the corresponding signed sparse comparisons. -/
theorem diff_sign {u : ℕ → ℕ} (hu : ∀ i, u i ≤ 1) (a i : ℕ) :
    (3 * binaryTail u i < 1 + phase a i → expansionTail 4 u i < expansionTail 4 (phase a) i) ∧
    (1 + (phase a i : ℝ) < 3 * binaryTail u i →
      expansionTail 4 (phase a) i < expansionTail 4 u i) :=
  ⟨fun h ↦ sparse_of_binary_lt hu (phase_bit a) (.inr (phase_interior a))
    (by linarith [phase_binary a i]),
   fun h ↦ sparse_of_binary_lt (phase_bit a) hu (.inl (phase_interior a))
    (by linarith [phase_binary a i])⟩

private theorem detect {u : ℕ → ℕ} (hu : ∀ i, u i ≤ 1) (a i : ℕ) {k s : ℤ}
    (hs : s = 1 ∨ s = -1) (hb : 3 * binaryTail u i ∈ Set.Ioo (k : ℝ) (k + 1)) :
    diff u a s i ≠ 0 ∧
      borrow u a s i = if s = 1 then (if k < 1 + phase a i then 1 else 0)
        else 1 - (if k < 1 + phase a i then 1 else 0) := by
  by_cases h : k < 1 + (phase a i : ℤ)
  · have hk : (k : ℝ) + 1 ≤ 1 + phase a i := by
      exact_mod_cast (show k + 1 ≤ 1 + (phase a i : ℤ) by omega)
    have ht := (diff_sign hu a i).1 (hb.2.trans_le hk)
    rcases hs with rfl | rfl <;> unfold borrow diff <;>
      norm_num [h, ht, ht.not_ge, sub_neg.mpr ht, ne_of_lt ht, sub_ne_zero.mpr ht.ne,
        sub_ne_zero.mpr ht.ne', ht.le]
  · have hk : 1 + (phase a i : ℝ) ≤ k := by exact_mod_cast le_of_not_gt h
    have ht := (diff_sign hu a i).2 (hk.trans_lt hb.1)
    rcases hs with rfl | rfl <;> unfold borrow diff <;>
      norm_num [h, ht, ht.not_ge, not_lt.mpr ht.le, ne_of_gt ht,
        sub_ne_zero.mpr ht.ne', sub_ne_zero.mpr ht.ne]

/-- At a lifted word the signed sparse differences never vanish, and exactly half
are negative, regardless of sign or phase. -/
theorem balanced_of_brackets {P : ℕ} {w u : ℕ → ℕ} {a : ℕ} {s : ℤ} {K L : ℕ → ℤ}
    (hu : ∀ i, u i ≤ 1) (hi : Input P (delta w a s) (borrow w a s))
    (hd : Division (delta w a s) (borrow w a s) K L (fun i ↦ u i)) (hb : Brackets u K L)
    {b : ℕ} (hb' : b ≤ 1) {t : ℤ} (ht : t = 1 ∨ t = -1) :
    (∀ i, diff u b t i ≠ 0) ∧ (∑ i ∈ range (6 * P), borrow u b t i) = 3 * P := by
  have h₁ (i : ℕ) := detect hu b (2 * i) ht (hb i).1
  have h₂ (i : ℕ) := detect hu b (2 * i + 1) ht (hb i).2
  constructor
  · intro i
    rcases (show i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 by omega) with h | h
    · rw [h]
      exact (h₁ _).1
    · rw [h]
      exact (h₂ _).1
  · have hs := (escapeCounts_proof P _ _ _ _ _ hi hd).2.2 b (by omega)
    rw [show 6 * P = 2 * (3 * P) by omega, sum_even_odd]
    simp_rw [fun i ↦ (h₁ i).2, fun i ↦ (h₂ i).2, fun i ↦ phase_even b i hb',
      fun i ↦ phase_odd b i hb', Nat.cast_sub hb', Nat.cast_one,
      show (1 : ℤ) + (1 - b) = 2 - b by ring]
    rcases ht with rfl | rfl
    · simpa using hs
    · norm_num [sum_add_distrib, sum_sub_distrib] at hs ⊢
      linarith

end RokickiConstant.CrossBase.Escape

#print axioms RokickiConstant.CrossBase.Escape.balanced_of_brackets
