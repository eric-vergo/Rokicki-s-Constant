/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagTestError
import research.PrimeLagMain

/-! # The finite cost of a one-sided window at prime anchors -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag

theorem side_square (n H R : ℕ) (right : Bool) :
    let Y := oddPrime n
    let Z := oddPrime (2*n)
    let L := divisorTest R 1 Y Z (testScale Y Z)
    ∑ p ∈ intervalPrimes Y Z, side n H R right p^2 =
      ∑ a ∈ Ioc 0 H, ∑ b ∈ Ioc 0 H, turnRe a * turnRe b *
        ∑ p ∈ intervalPrimes Y Z, L (offset right p a) * L (offset right p b) := by
  intro Y Z L
  unfold side
  dsimp only
  simp_rw [sq,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun p _ ↦ mul_mul_mul_comm ..

theorem side_finite (n H R : ℕ) (right : Bool) (hr : R^2 ≤ cutoff n)
    (hy : cutoff n < oddPrime n) (hh : H ≤ oddPrime n) {W : ℝ} {E : ℕ → ℝ}
    (he : ∀ m, 0 ≤ E m)
    (hv : ∀ m ∈ squarefreeRange (cutoff n),
      primeDiscrepancy (oddPrime n) (oddPrime (2*n)) m (E m))
    (hw : ∑ m ∈ squarefreeRange (cutoff n), (divisorsCount m:ℝ)^2 * E m ≤ W)
    {C : ℝ} (hm : ∑ a ∈ Ioc 0 H, ∑ b ∈ Ioc 0 H, turnRe a * turnRe b * mainPair R a b ≤
      C * H * (1 + log R + (1 + log H)^2)) :
    let Y := oddPrime n
    let Z := oddPrime (2*n)
    let c := testScale Y Z
    ∑ p ∈ intervalPrimes Y Z, side n H R right p^2 ≤
      c^2*n*(C*H*(1+log R+(1+log H)^2)) +
        (H:ℝ)^2 * (c^2 * ramanujanMain R 1 0 ^ 4 * (W + 2*H*R^2)) := by
  intro Y Z c
  let B := c^2 * ramanujanMain R 1 0 ^ 4 * (W + 2*H*R^2)
  have hb : (H:ℝ)^2 * B = ∑ _a ∈ Ioc 0 H, ∑ _b ∈ Ioc 0 H, B := by
    simp [sq,mul_assoc]
  rw [side_square,hb]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity)) le_rfl)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a ha ↦ ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun b h₁ ↦ ?_
  have h := twoTestErrorLaw_proof R H _ _ _ hr hy hh E he hv a b
    (mem_Ioc.mp ha).2 (mem_Ioc.mp h₁).2 right c
  rw [interval_count] at h
  have hu := h.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left hw _) (by positivity))
  have ht : |turnRe a * turnRe b| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (turn_abs_le _) (turn_abs_le _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hp := (mul_le_mul ht hu (abs_nonneg _) zero_le_one)
  rw [← abs_mul,one_mul] at hp
  change turnRe a * turnRe b * (∑ p ∈ intervalPrimes Y Z,
      divisorTest R 1 Y Z c (offset right p a) * divisorTest R 1 Y Z c (offset right p b)) ≤
      c^2*n*(turnRe a * turnRe b * mainPair R a b) + B
  unfold B
  linarith only [(abs_le.mp hp).2]

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.side_finite
