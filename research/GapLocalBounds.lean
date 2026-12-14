/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapCandidateTargets

/-! # Local bounds and congruences on one group -/

open Finset
namespace RokickiConstant.GapModel.Schedule

variable {M N : ℕ} {h : ℕ → ℕ} {S : Schedule M N h} {a b n : ℕ} {x d : ℕ → ℕ}

theorem ceiling_prime (S : Schedule M N h) (n : ℕ) : S.ceiling n ≤ primes n := by
  unfold ceiling
  split
  · rename_i hn
    exact (S.valid _ _ (S.cut_idx hn)).2.2.1
  · exact Nat.zero_le _

theorem amplitude_mono (S : Schedule M N h) : Monotone S.amplitude := by
  intro i j hij
  unfold amplitude
  split
  · rename_i hi
    rw [ite_eq_left (hi.trans hij)]
    exact S.lift_mono (S.idx_mono hij)
  · exact Nat.zero_le _

theorem threshold_lt_amplitude (ha : S.cut 0 ≤ a) : S.B (S.idx a) < S.amplitude a := by
  rw [amplitude, ite_eq_left ha]
  exact S.threshold_lt _

theorem amplitude_bound (S : Schedule M N h) (n : ℕ) : S.amplitude n ≤ S.ceiling n := by
  unfold amplitude ceiling
  split
  · exact (S.lift_le _).trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self ..))
  · exact le_rfl

theorem anchor_bounds (ha : S.cut 0 ≤ a) :
    primes a ≤ S.anchor a ∧ S.anchor a + 2*S.amplitude a ≤ primes a + S.ceiling a ∧
    S.anchor a ≡ primes a [MOD S.modulus a] := by
  let i := S.idx a
  have hv := (S.valid _ _ (S.cut_idx ha)).2.2.2.2.1
  obtain ⟨hl, hu, hm, _⟩ := (S.level i).slots a hv
  rw [amplitude, ceiling, ite_eq_left ha, ite_eq_left ha]
  exact ⟨hl, hu.trans (Nat.add_le_add_left (S.window_le _) _), hm.of_dvd (S.level i).modulus⟩

theorem Group.lower_bound (G : S.Group a b) (hn : n ∈ Ico a b) :
    primes n ≤ S.lower a n ∧ S.lower a n ≤ primes n + S.ceiling a := by
  have hp : primes a ≤ primes n :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (mem_Ico.mp hn).1
  have hu := anchor_bounds G.late
  unfold lower
  split <;> omega

theorem Group.pointwise (G : S.Group a b) (O : S.Output a b d x) (hn : n ∈ Ico a b) :
    primes n ≤ x n ∧ x n ≤ primes n + S.ceiling n ∧ x n ≡ primes n [MOD S.modulus n] := by
  have hle := (mem_Ico.mp hn).1
  have hc := S.ceiling_mono hle
  rw [modulus, G.stage hn]
  change _ ∧ _ ∧ x n ≡ primes n [MOD S.modulus a]
  by_cases hi : S.isolated a
  · obtain ⟨t, ht, hu, he⟩ := O.isolated hi
    rw [he n hn]
    split
    · refine ⟨by omega, by omega, ?_⟩
      simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr ht).add_left (primes n)
    · simp [Nat.ModEq]
  · obtain ⟨t, ht, hu, he⟩ := O.packed hi
    have hp : primes a ≤ primes n :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hle
    obtain ⟨hl, hv, hm⟩ := anchor_bounds G.late
    rw [he n hn]
    refine ⟨by omega, by omega, ?_⟩
    have hf : t ≡ 0 [MOD S.modulus a] := Nat.modEq_zero_iff_dvd.mpr ht
    simpa only [Nat.add_sub_of_le hp, add_zero] using
      (hm.add_right (primes n - primes a)).add hf

end RokickiConstant.GapModel.Schedule
