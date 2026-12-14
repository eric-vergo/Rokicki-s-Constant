/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ShellShiftTargets
import research.RaceProjection
import research.RaceShift

/-! # The prime-shell energy bound from shifted correlations -/

open Finset Filter Topology

namespace RokickiConstant.MarkedMoments

private theorem prime_window (q : ℕ → ℝ) (n H x : ℕ) :
    testWindow (oddPrime (2 * n)) H q (shellPrimes n) x =
      ∑ j ∈ range n, if x ∈ Ico (oddPrime (n+j)) (oddPrime (n+j) + H) then
        q (oddPrime (n+j)) else 0 := by
  unfold testWindow shellPrimes
  simp only [mul_sum, mul_ite, mul_one, mul_zero, ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have hm : oddPrime (n+j) ∈ range (oddPrime (2*n)) :=
    mem_range.mpr (oddPrime_strictMono (by have := mem_range.mp hj; omega))
  rw [sum_eq_single_of_mem _ hm]
  · simp
  · intro i _ hi
    simp [hi]

private theorem prime_window_re (n H x : ℕ) :
    testWindow (oddPrime (2 * n)) H turnRe (shellPrimes n) x = 0 := by
  rw [prime_window]
  apply sum_eq_zero
  intro j _
  rcases oddPrime_mod_four (n+j) with h | h <;> simp [turnRe, h]

private theorem prime_window_im (n H x : ℕ) :
    testWindow (oddPrime (2 * n)) H turnIm (shellPrimes n) x = shellLead n H x := by
  rw [prime_window, shellLead]
  apply sum_congr rfl
  intro j _
  rcases oddPrime_mod_four (n+j) with h | h <;> simp [turnIm, raceSign, h]

private theorem shellProjection_eq (n H : ℕ) (A B : ℕ → ℝ) (hH : 0 < H) :
    shiftProjection H (shellShift n A B) =
      windowProduct (oddPrime (2*n)) H A B / (H * (n : ℝ)) := by
  rw [raceProjectionLaw_proof, mul_div_mul_left _ _ (by positivity : (H : ℝ) ≠ 0)]
  simp only [shiftProjection, shellShift, ← mul_div_assoc, ← sum_div, add_div]
  ring

theorem shellProjection_le (n H : ℕ) (L : ℕ → ℝ) (hH : 0 < H) :
    2 * shiftProjection H (shellShift n (shellPrimes n) L) -
      shiftProjection H (shellShift n L L) ≤ shellEnergy n H / (H * (n : ℝ)) := by
  rw [shellProjection_eq _ _ _ _ hH, shellProjection_eq _ _ _ _ hH,
    ← mul_div_assoc, ← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold windowProduct shellEnergy
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  rw [prime_window_re, prime_window_im]
  nlinarith [sq_nonneg (shellLead n H x - testWindow (oddPrime (2*n)) H turnIm L x),
    sq_nonneg (testWindow (oddPrime (2*n)) H turnRe L x)]

theorem shellShiftLaw_proof : shellShiftLaw := by
  refine ⟨shellProjection_le, ?_⟩
  intro H R B Y Z c w θ hH h a ha
  obtain ⟨hm, hs⟩ := h
  have ht := ((shiftProjection_tendsto _ _ _ _ _ _ hm).const_mul 2).sub
    (shiftProjection_tendsto _ _ _ _ _ _ hs)
  rw [show 2 * θ - θ = θ by ring] at ht
  filter_upwards [hH, ht.eventually (lt_mem_nhds ha)] with n hn he
  exact he.trans_le (shellProjection_le n _ _ hn)

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.shellShiftLaw_proof
