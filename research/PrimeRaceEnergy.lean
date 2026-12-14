/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeRaceTargets

/-! # Triangular smoothing and the exact short-race second moment -/

open Real Finset

namespace RokickiConstant.MarkedMoments

private noncomputable def pulse (H m x : ℕ) : ℝ :=
  if x ∈ Ico (oddPrime m) (oddPrime m + H) then raceSign m else 0

private theorem pulse_sum (m n H T : ℕ) (hm : m ≤ n) (ht : oddPrime n + H ≤ T) :
    ∑ x ∈ range T, pulse H m x * pulse H n x =
      raceSign m * raceSign n * overlap H m n := by
  have hp := oddPrime_strictMono.monotone hm
  let I := Ico (oddPrime n) (oddPrime m + H)
  have he (x : ℕ) : pulse H m x * pulse H n x =
      if x ∈ I then raceSign m * raceSign n else 0 := by
    simp only [pulse, I, mem_Ico]
    split_ifs <;> first | omega | ring
  simp_rw [he]
  rw [← sum_filter, show ((range T).filter fun x ↦ x ∈ I) = I by
    ext x
    simp [I]
    omega, sum_const, nsmul_eq_mul, mul_comm]
  have hc : I.card = overlap H m n := by unfold I overlap; rw [Nat.card_Ico]; omega
  rw [hc]

private theorem energy_aux (N H T : ℕ) (ht : oddPrime N + H ≤ T) :
    ∑ x ∈ range T, lead N H x ^ 2 = H * (N : ℝ) + 2 * triangularRace N H := by
  induction N with
  | zero => simp [lead, triangularRace]
  | succ N ih =>
    have hm : oddPrime N + H ≤ T :=
      (Nat.add_le_add_right (oddPrime_strictMono.monotone (Nat.le_succ N)) _).trans ht
    have he (x : ℕ) : lead (N + 1) H x = lead N H x + pulse H N x := by
      unfold lead pulse
      rw [sum_range_succ]
    have hcross : ∑ x ∈ range T, lead N H x * pulse H N x =
        ∑ m ∈ range N, raceSign m * raceSign N * overlap H m N := by
      change ∑ x ∈ range T, (∑ m ∈ range N, pulse H m x) * pulse H N x = _
      simp_rw [sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun m hm' ↦ pulse_sum m N H T (mem_range.mp hm').le hm
    have hdiag : ∑ x ∈ range T, pulse H N x ^ 2 = H := by
      have hs : raceSign N * raceSign N = 1 := by unfold raceSign; split <;> norm_num
      simpa only [sq, hs, overlap, Nat.sub_self, Nat.sub_zero, one_mul] using
        pulse_sum N N H T le_rfl hm
    simp_rw [he, add_sq, mul_assoc (2 : ℝ)]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hcross, hdiag, ih hm]
    unfold triangularRace
    rw [sum_range_succ, Nat.cast_add, Nat.cast_one]
    ring

theorem raceEnergy_eq (N H : ℕ) : raceEnergy N H = H * (N : ℝ) + 2 * triangularRace N H :=
  energy_aux N H _ le_rfl

private theorem triangular_diff (N H : ℕ) :
    triangularRace N (H + 1) - triangularRace N H = rectangularRace N H := by
  unfold triangularRace rectangularRace
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  unfold overlap
  split
  · rename_i h
    rw [show H + 1 - (oddPrime n - oddPrime m) = H - (oddPrime n - oddPrime m) + 1 by omega]
    push_cast
    ring
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.sub_eq_zero_of_le (by omega)]
    simp

theorem raceEnergyLaw_proof : raceEnergyLaw := by
  intro N H
  refine ⟨raceEnergy_eq N H, ?_⟩
  rw [raceEnergy_eq, raceEnergy_eq, ← triangular_diff, Nat.cast_add, Nat.cast_one]
  ring

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.raceEnergyLaw_proof
