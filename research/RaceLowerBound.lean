/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RaceLowerBoundTargets

/-! # Cancellation at odd divisor steps and a lower bound for race energy -/

open Finset Filter Topology

namespace RokickiConstant.MarkedMoments

theorem twistedDivisor_eq (d t : ℕ) (hd : Odd d) :
    twistedDivisor d t = ((-1 : ℝ) ^ (t / d) - 1) / 2 := by
  unfold twistedDivisor
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih]
    by_cases h : d ∣ t + 1
    · have hp : (-1 : ℝ) ^ (t + 1) = (-1 : ℝ) ^ ((t + 1) / d) := by
        calc
          _ = (-1 : ℝ) ^ (d * ((t + 1) / d)) := by rw [Nat.mul_div_cancel' h]
          _ = _ := by rw [pow_mul, hd.neg_one_pow]
      simp only [h, ↓reduceIte]
      rw [hp, Nat.succ_div_of_dvd h, pow_succ]
      ring
    · simp [h, Nat.succ_div_of_not_dvd h]

theorem twistedModel_error (H : ℕ) (D : ℝ) (b : ℕ → ℝ) :
    |twistedModel H D b - D| ≤ 2 * ∑ k ∈ range H, |b k| := by
  by_cases hz : H = 0
  · simp [hz, twistedModel]
  unfold twistedModel
  rw [add_sub_cancel_left, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (Nat.cast_nonneg H : (0 : ℝ) ≤ H), div_le_iff₀ (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _t ∈ range H, ∑ k ∈ range H, |b k| := by
      refine sum_le_sum fun t _ => (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun k _ => ?_
      rw [abs_mul, twistedDivisor_eq _ _ ⟨k, rfl⟩]
      apply mul_le_of_le_one_right (abs_nonneg _)
      rw [neg_one_pow_eq_ite]
      split <;> norm_num
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

/-- The comparison follows from nonnegativity of the squared distance
between the two translated sums, including the unused real coordinate. -/
theorem test_le_energy (N H : ℕ) (u v : ℕ → ℝ) :
    2 * mixedTest N H v - squareTest N H u v ≤ raceEnergy N H / (H * (N : ℝ)) := by
  unfold mixedTest squareTest raceEnergy
  rw [← mul_div_assoc, ← sub_div, mul_sum, ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  nlinarith [sq_nonneg (lead N H x - v x), sq_nonneg (u x)]

theorem raceEnergy_eventually_gt (H : ℕ → ℕ) (h : raceTestInput H)
    (c : ℝ) (hc : c < 1 / 2) :
    ∀ᶠ N in atTop, c < raceEnergy N (H N) / (H N * (N : ℝ)) := by
  obtain ⟨θ, hθ, hθ'⟩ := exists_between (max_lt hc (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨D, b, u, v, hD, hb, hm, hs⟩ := h θ ((le_max_right _ _).trans_lt hθ) hθ'
  let M := fun N ↦ twistedModel (H N) (D N) (b N)
  have he : Tendsto (fun N ↦ M N - D N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun N ↦ twistedModel_error _ _ _)
      (by simpa using hb.const_mul 2)
  have hM : Tendsto M atTop (𝓝 θ) := by
    simpa only [sub_add_cancel, zero_add] using he.add hD
  have ht : Tendsto (fun N ↦ 2 * mixedTest N (H N) (v N) -
      squareTest N (H N) (u N) (v N)) atTop (𝓝 θ) := by
    have ht' := ((hm.add hM).const_mul 2).sub (hs.add hM)
    simpa only [M, sub_add_cancel, zero_add, show 2 * θ - θ = θ by ring] using ht'
  filter_upwards [ht.eventually (lt_mem_nhds ((le_max_left _ _).trans_lt hθ))] with N hN
  exact hN.trans_le (test_le_energy N (H N) (u N) (v N))

theorem raceLowerBoundLaw_proof : raceLowerBoundLaw :=
  ⟨twistedDivisor_eq, test_le_energy, raceEnergy_eventually_gt⟩

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.raceLowerBoundLaw_proof
