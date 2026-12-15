/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseEighthDivision
import research.CrossBaseThirdDivision

/-! # Interleaved binary digits of a signed sparse difference -/

namespace RokickiConstant.CrossBase.Eighth

/-- The wrap is one precisely when the signed binary difference is negative. -/
noncomputable def lower (w v : ℕ → ℕ) (i : ℕ) : Bool :=
  decide (binaryTail v i < binaryTail w i)

/-- Binary difference reduced to the unit interval. -/
noncomputable def gap (w v : ℕ → ℕ) (i : ℕ) : ℝ :=
  binaryTail v i - binaryTail w i + (lower w v i).toNat

/-- A sparse difference has a two-bit decomposition, with a wrap bit
and the leading digit of the reduced binary difference. -/
structure Sparse (w v : ℕ → ℕ) (b : ℕ → Bool) : Prop where
  hw : ∀ i, w i ≤ 1
  hv : ∀ i, v i ≤ 1
  sign : ∀ i, (lower w v i = false ∧ expansionTail 4 w i < expansionTail 4 v i) ∨
    (lower w v i = true ∧ expansionTail 4 v i < expansionTail 4 w i)
  digits : ∀ i, (v i : ℝ) - w i =
    (b i).toNat - 2 * ((lower w v i).toNat : ℝ) + (lower w v (i + 1)).toNat

variable {w u v : ℕ → ℕ}

theorem gap_orbit (hw : ∀ i, w i ≤ 1) (hv : ∀ i, v i ≤ 1)
    (hi : ∀ i, binaryTail w i ∈ Set.Ioo 0 1) (hj : ∀ i, binaryTail v i ∈ Set.Ioo 0 1)
    (hne : ∀ i, binaryTail w i ≠ binaryTail v i) : Orbit (gap w v) := by
  constructor
  · intro i
    rcases (hne i).lt_or_gt with h | h
    · simp [gap, lower, h.not_gt, Set.mem_Ioo]
      constructor <;> linarith [(hi i).1, (hj i).2]
    · simp [gap, lower, h, Set.mem_Ioo]
      linarith [(hi i).2, (hj i).1]
  · intro i
    refine ⟨(v i : ℤ) - w i + 2 * (lower w v i).toNat - (lower w v (i + 1)).toNat, ?_⟩
    unfold gap
    rw [binaryTail_succ hw, binaryTail_succ hv]
    push_cast
    ring

theorem sparse_gap (hw : ∀ i, w i ≤ 1) (hv : ∀ i, v i ≤ 1)
    (hi : ∀ i, binaryTail w i ∈ Set.Ioo 0 1) (hj : ∀ i, binaryTail v i ∈ Set.Ioo 0 1)
    (hne : ∀ i, binaryTail w i ≠ binaryTail v i) :
    Sparse w v (fun i ↦ lead (gap w v i)) := by
  refine ⟨hw, hv, ?_, ?_⟩
  · intro i
    have hne' : expansionTail 4 w i ≠ expansionTail 4 v i := by
      intro he
      have hp := abs_pos.mpr (sub_ne_zero.mpr (hne i))
      obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (|binaryTail w i - binaryTail v i|⁻¹)
        (by norm_num : (1 : ℝ) < 2)
      exact ((inv_lt_comm₀ hp (by positivity : (0 : ℝ) < 2 ^ L)).mp hL).not_ge
        (binaryTail_close_of_sparseTail_close (by decide : 3 ≤ 4) hw hv L i
          (by rw [he, sub_self, abs_zero]; positivity))
    rcases hne'.lt_or_gt with h | h
    · have ht := binaryTail_lt_of_sparseTail_lt (by decide) hw hv (.inl hi) h
      exact .inl ⟨by simp [lower, ht.not_gt], h⟩
    · have ht := binaryTail_lt_of_sparseTail_lt (by decide) hv hw (.inl hj) h
      exact .inr ⟨by simp [lower, ht], h⟩
  · intro i
    have g := gap_orbit hw hv hi hj hne
    have ht := lead_shift (g.unit i) (g.unit (i + 1)) (g.shift i)
    rw [show gap w v (i + 1) = 2 * binaryTail v i - v i -
        (2 * binaryTail w i - w i) + (lower w v (i + 1)).toNat by
      rw [gap, binaryTail_succ hw, binaryTail_succ hv]] at ht
    dsimp only [gap] at ht ⊢
    linarith

theorem parity_cast (i : ℕ) : ((parity i).toNat : ℝ) = Third.bit i := by
  unfold parity Third.bit
  rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with h | h <;> rw [h] <;> norm_num

theorem lower_cast (w v : ℕ → ℕ) (i : ℕ) :
    ((lower w v i).toNat : ℝ) = Third.wrap w v i := by
  by_cases h : binaryTail v i < binaryTail w i <;> simp [lower, Third.wrap, h]

theorem sparse_third (h : Third.Pair u v) : Sparse u v parity := by
  refine ⟨h.hu, h.hv, ?_, ?_⟩
  · intro i
    rcases h.sparse i with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · left
      refine ⟨?_, h₂⟩
      unfold Third.wrap at h₁
      split at h₁ <;> simp_all [lower]
    · right
      refine ⟨?_, h₂⟩
      unfold Third.wrap at h₁
      split at h₁ <;> simp_all [lower]
  · intro i
    rw [parity_cast, lower_cast, lower_cast]
    exact_mod_cast h.digit i

end RokickiConstant.CrossBase.Eighth
