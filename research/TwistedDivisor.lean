/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RaceLowerBound
import research.TwistedDivisorTargets

/-! # A finite triangular estimate for divisor sums at frequency one quarter -/

open Finset

namespace RokickiConstant.MarkedMoments

private theorem pair_sum (f : ℕ → ℝ) (H : ℕ) :
    ∑ d ∈ range (2 * H), f d =
      (∑ k ∈ range H, f (2 * k)) + ∑ k ∈ range H, f (2 * k + 1) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
    ring

private theorem fold_divisors (w : ℕ → ℝ) (hw : ∀ d, 4 ∣ d → w d = 0)
    {j H : ℕ} (hj : 0 < j) (hH : j ≤ H) :
    ∑ d ∈ (2 * j).divisors, w d =
      ∑ k ∈ range H, if 2 * k + 1 ∣ j then foldedWeight w k else 0 := by
  let f := fun d ↦ if d ∣ 2 * j then w d else 0
  have hfull : ∑ d ∈ (2 * j).divisors, w d = ∑ d ∈ range (2 * (2 * H)), f d := by
    unfold f
    rw [← sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_range]
    exact ⟨fun ⟨hd, _⟩ ↦ ⟨by have := Nat.le_of_dvd (by omega : 0 < 2 * j) hd; omega, hd⟩,
      fun ⟨_, hd⟩ ↦ ⟨hd, by omega⟩⟩
  have hodd : ∑ k ∈ range (2 * H), f (2 * k + 1) = ∑ k ∈ range H, f (2 * k + 1) := by
    symm
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    have hn : ¬ 2 * k + 1 ∣ 2 * j := fun h ↦ by
      have := Nat.le_of_dvd (by omega : 0 < 2 * j) h
      simp only [mem_range] at hk
      omega
    simp [f, hn]
  have hfour (k : ℕ) : f (2 * (2 * k)) = 0 := by
    have hz := hw (2 * (2 * k)) ⟨k, by ring⟩
    simp [f, hz]
  rw [hfull, pair_sum, hodd, pair_sum (fun d ↦ f (2 * d))]
  simp only [hfour, sum_const_zero, zero_add, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hi : 2 * k + 1 ∣ 2 * j ↔ 2 * k + 1 ∣ j :=
    ⟨ho.coprime_two_right.dvd_of_dvd_mul_left, fun h ↦ dvd_mul_of_dvd_right h 2⟩
  simp only [f, foldedWeight, hi, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
  split <;> ring

private theorem triangle_sum (H : ℕ) (a : ℕ → ℝ) :
    ∑ j ∈ range H, ((H - 2 * (j + 1) : ℕ) : ℝ) * a j =
      ∑ t ∈ range H, ∑ j ∈ range (t / 2), a j := by
  have he (t : ℕ) (ht : t ∈ range H) :
      ∑ j ∈ range (t / 2), a j =
        ∑ j ∈ range H, if 2 * (j + 1) ≤ t then a j else 0 := by
    rw [← sum_filter]
    congr 1
    ext j
    simp only [mem_range, mem_filter] at *
    omega
  rw [sum_congr rfl he, sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter, show ((range H).filter fun t ↦ 2 * (j + 1) ≤ t) =
      Ico (2 * (j + 1)) H by ext; simp [and_comm], sum_const, Nat.card_Ico, nsmul_eq_mul]

private theorem triangularDivisor_eq (w : ℕ → ℝ) (hw : ∀ d, 4 ∣ d → w d = 0) (H : ℕ) :
    triangularDivisor w H =
      ∑ t ∈ range H, ∑ k ∈ range H, foldedWeight w k * twistedDivisor (2*k+1) (t/2) := by
  unfold triangularDivisor
  simp_rw [mul_assoc]
  rw [triangle_sum]
  apply sum_congr rfl
  intro t ht
  simp only [twistedDivisor, mul_sum]
  rw [sum_comm (s := range H)]
  apply sum_congr rfl
  intro j hj
  simp only [mem_range] at ht hj
  rw [← mul_sum, fold_divisors w hw (j := j + 1) (H := H) (by omega) (by omega), mul_sum]
  apply sum_congr rfl
  intro k _
  split <;> ring

theorem twistedDivisorLaw_proof : twistedDivisorLaw := by
  intro w hw H D
  constructor
  · rw [triangularDivisor_eq w hw, twistedModel]
  by_cases hz : H = 0
  · simp [hz, triangularDivisor]
  have he := twistedModel_error H 0 (foldedWeight w)
  rw [← show (0 : ℝ) + 2 * triangularDivisor w H / H = twistedModel H 0 (foldedWeight w)
    by rw [triangularDivisor_eq w hw, twistedModel], zero_add, sub_zero, abs_div,
    abs_of_nonneg (Nat.cast_nonneg H : (0 : ℝ) ≤ H), abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by positivity)] at he
  linarith

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.twistedDivisorLaw_proof
