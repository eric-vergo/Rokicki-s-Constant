/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagSquareTargets
import research.ShellShift

/-! # The imaginary test retains the full mixed projection -/

open Finset Filter Real Topology
namespace RokickiConstant.MarkedMoments.Lag

private theorem prime_test (n H x : ℕ) (q : ℕ → ℝ) :
    testWindow (oddPrime (2*n)) H q (shellPrimes n) x =
      ∑ j ∈ range n, if x ∈ Ico (oddPrime (n+j)) (oddPrime (n+j) + H) then
        q (oddPrime (n+j)) else 0 := by
  simp only [testWindow,shellPrimes,mul_sum,mul_ite,mul_one,mul_zero,ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  have hm : oddPrime (n+j) ∈ range (oddPrime (2*n)) :=
    mem_range.mpr (oddPrime_strictMono (by have := mem_range.mp hj; omega))
  rw [sum_eq_single_of_mem _ hm]
  · simp
  · exact fun i _ hi ↦ by simp [hi]

theorem prime_test_pair (n H x : ℕ) :
    testWindow (oddPrime (2*n)) H turnRe (shellPrimes n) x = 0 ∧
    testWindow (oddPrime (2*n)) H turnIm (shellPrimes n) x = shellLead n H x := by
  rw [prime_test,prime_test,shellLead]
  constructor
  · refine sum_eq_zero fun j _ ↦ ?_
    rcases oddPrime_mod_four (n+j) with h | h <;> simp [turnRe,h]
  · refine sum_congr rfl fun j _ ↦ ?_
    rcases oddPrime_mod_four (n+j) with h | h <;> simp [turnIm,raceSign,h]

private theorem scale_projection (n H : ℕ) (A B : ℕ → ℝ) (hH : 0 < H) :
    shiftProjection H (shellShift n A B) =
      windowProduct (oddPrime (2*n)) H A B / (H * (n : ℝ)) := by
  rw [raceProjectionLaw_proof, mul_div_mul_left _ _ (by positivity : (H : ℝ) ≠ 0)]
  simp only [shiftProjection, shellShift, ← mul_div_assoc, ← sum_div, add_div]
  ring

theorem signed_projection_lead (n H R : ℕ) (hh : 0 < H) :
    let L := divisorTest R 1 (oddPrime n) (oddPrime (2*n)) (testScale (oddPrime n) (oddPrime (2*n)))
    2 * shiftProjection H (shellShift n (shellPrimes n) L) -
      shiftProjection H (shellShift n L L) ≤ signedProjection n H R / (H * (n:ℝ)) := by
  intro L
  rw [scale_projection _ _ _ _ hh,scale_projection _ _ _ _ hh,← mul_div_assoc,← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold windowProduct signedProjection
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  rw [(prime_test_pair n H x).1,(prime_test_pair n H x).2]
  unfold signedTest
  dsimp only [L]
  nlinarith only [sq_nonneg (testWindow (oddPrime (2*n)) H turnRe
    (divisorTest R 1 (oddPrime n) (oddPrime (2*n)) (testScale (oddPrime n) (oddPrime (2*n)))) x)]

theorem projection_of_shift (H R : ℕ → ℕ) (hh : ∀ᶠ n in atTop, 0 < H n)
    (ht : shellShiftInput H R (fun _ ↦ 1) oddPrime (fun n ↦ oddPrime (2*n))
      (fun n ↦ testScale (oddPrime n) (oddPrime (2*n)))
      (fun n ↦ mainScale n (oddPrime n) (oddPrime (2*n))) (1/6)) :
    ∀ᶠ n in atTop, 0 < R n ∧ H n * (n:ℝ) / 8 ≤ signedProjection n (H n) (R n) := by
  obtain ⟨hm,hs⟩ := ht
  have h := ((shiftProjection_tendsto _ _ _ _ _ _ hm).const_mul 2).sub
    (shiftProjection_tendsto _ _ _ _ _ _ hs)
  filter_upwards [hh,eventually_gt_atTop 0,
    h.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/8 < 2*(1/6)-1/6))]
      with n hH hn hs'
  have hu := (lt_div_iff₀ (by positivity : 0 < (H n:ℝ)*n)).mp
    (lt_of_lt_of_le hs' (signed_projection_lead n (H n) (R n) hH))
  refine ⟨?_,by linarith only [hu]⟩
  by_contra! he
  have hz : R n = 0 := by omega
  simp [hz,signedProjection,signedTest,testWindow,divisorTest,testModuli] at hu
  linarith only [hu,show 0 < (H n:ℝ)*n by positivity]

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.projection_of_shift
