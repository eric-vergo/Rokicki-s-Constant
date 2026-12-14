/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionBlocks

/-! # Sixty-four intervals cover all switched readings -/

namespace RokickiConstant.SparseDeletion

/-- Prefix ending immediately before slot six, with slots indexed from zero. -/
def maskWord (a b c d e f : Bool) : ℕ :=
  let w₁ := appendBlock 0 2 0 0 a
  let w₂ := appendBlock 2 11 1 w₁ b
  let w₃ := appendBlock 11 51 2 w₂ c
  let w₄ := appendBlock 51 263 3 w₃ d
  let w₅ := appendBlock 263 1589 4 w₄ e
  appendBlock 1589 11138 5 w₅ f

open Classical in
theorem outputWord_eq (a : ℕ → Prop) :
    outputWord a 11138 = maskWord (decide (a 0)) (decide (a 1)) (decide (a 2))
      (decide (a 3)) (decide (a 4)) (decide (a 5)) := by
  have h₀ : outputWord a 0 = 0 := by simp [outputWord, word]
  have h₁ := output_word_step a pairSlot_zero pairSlot_one (by decide) h₀
  have h₂ := output_word_step a pairSlot_one pairSlot_two (by decide) h₁
  have h₃ := output_word_step a pairSlot_two pairSlot_three (by decide) h₂
  have h₄ := output_word_step a pairSlot_three pairSlot_four (by decide) h₃
  have h₅ := output_word_step a pairSlot_four pairSlot_five (by decide) h₄
  exact output_word_step a pairSlot_five pairSlot_six (by decide) h₅

def maskScale : ℕ := 2^11138

/-- The closed interval specified by one numerator suffices for the exclusion. -/
def intervalExclusion (A : ℕ) : Prop :=
  ∀ x : ℝ, (A : ℝ) / maskScale ≤ x → x ≤ ((A+1 : ℕ) : ℝ) / maskScale →
    Height.ExcludesHeight x 2 (2^3690)

theorem quadraticMask_of_intervals (h : ∀ a b c d e f, intervalExclusion (maskWord a b c d e f)) :
    quadraticMaskLaw := by
  classical
  intro a
  have he := word_encloses (d := Real.rokickiDigit ∘ selector a)
    (fun _ ↦ Real.rokickiDigit_le_one _) 11138
  have hu : intervalExclusion (outputWord a 11138) := by rw [outputWord_eq]; apply h
  apply hu
  · simpa only [outputWord, primeReading, maskScale, Nat.cast_pow, Nat.cast_ofNat] using he.1
  · simpa only [outputWord, primeReading, maskScale, Nat.cast_pow, Nat.cast_ofNat] using he.2

end RokickiConstant.SparseDeletion
