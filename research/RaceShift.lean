/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RaceShiftTargets
import research.RamanujanRace

/-! # Summing uniform correlation errors over visible shifts -/

open Finset Filter Topology

namespace RokickiConstant.MarkedMoments

private noncomputable def taper (H j : ℕ) : ℝ :=
  ((H - 2 * (j + 1) : ℕ) : ℝ) * (-1 : ℝ) ^ (j + 1)

private theorem weighted_error (H R B : ℕ) (c δ : ℝ) (C : ℕ → ℝ)
    (h : ∀ h ≤ H, |C h - c * ramanujanMain R B h| ≤ δ) :
    |(∑ j ∈ range H, taper H j * C (2 * (j + 1))) - c * ramanujanTriangle R B H| ≤
      H * ((H : ℝ) * δ) := by
  have hd : 0 ≤ δ := (abs_nonneg _).trans (h 0 (Nat.zero_le _))
  unfold ramanujanTriangle
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range H, (H : ℝ) * δ := by
      apply sum_le_sum
      intro j _
      unfold taper
      rw [mul_left_comm c, ← mul_sub, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
      by_cases hs : 2 * (j + 1) ≤ H
      · exact mul_le_mul (by exact_mod_cast Nat.sub_le H (2 * (j + 1))) (h _ hs)
          (abs_nonneg _) (Nat.cast_nonneg _)
      · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul]
        positivity
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

theorem projection_error (H R B : ℕ) (c δ : ℝ) (C : ℕ → ℝ)
    (h : ∀ h ≤ H, |C h - c * ramanujanMain R B h| ≤ δ) :
    |shiftProjection H C - c * ramanujanMain R B 0| ≤
      (1 + 2 * (H : ℝ)) * δ +
        2 * (|c| * ∑ k ∈ range H, |foldedWeight (ramanujanWeight R B) k|) := by
  have h0 := h 0 (Nat.zero_le _)
  by_cases hz : H = 0
  · simpa [hz, shiftProjection] using h0
  let A := ∑ j ∈ range H, taper H j * C (2 * (j + 1))
  have he : |A| ≤ H * ((H : ℝ) * δ) + |c| *
      (H * ∑ k ∈ range H, |foldedWeight (ramanujanWeight R B) k|) := by
    have ha := abs_add_le (A - c * ramanujanTriangle R B H) (c * ramanujanTriangle R B H)
    rw [sub_add_cancel, abs_mul c] at ha
    exact ha.trans (add_le_add (weighted_error H R B c δ C h)
      (mul_le_mul_of_nonneg_left (ramanujanRaceLaw_proof R B H).2.2.1 (abs_nonneg _)))
  change |C 0 + 2 * A / H - c * ramanujanMain R B 0| ≤ _
  rw [add_sub_right_comm]
  refine (abs_add_le _ _).trans ((add_le_add_left h0 _).trans ?_)
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (Nat.cast_nonneg H : (0 : ℝ) ≤ H), ← le_sub_iff_add_le',
    div_le_iff₀ (by positivity)]
  linarith

theorem shiftProjection_tendsto (H R B : ℕ → ℕ) (c : ℕ → ℝ) (C : ℕ → ℕ → ℝ) (θ : ℝ)
    (h : shiftInput H R B c C θ) :
    Tendsto (fun n ↦ shiftProjection (H n) (C n)) atTop (𝓝 θ) := by
  obtain ⟨hD, hb, δ, hd, he⟩ := h
  have ht : Tendsto (fun n ↦ shiftProjection (H n) (C n) -
      c n * ramanujanMain (R n) (B n) 0) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (he.mono fun n hn ↦ projection_error _ _ _ _ _ _ hn) ?_
    simpa using hd.add (hb.const_mul 2)
  simpa only [sub_add_cancel, zero_add] using ht.add hD

theorem raceShiftLaw_proof : raceShiftLaw := ⟨projection_error, shiftProjection_tendsto⟩

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.raceShiftLaw_proof
