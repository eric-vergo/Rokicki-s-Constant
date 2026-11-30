/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ThresholdHorizonTargets
import research.GrowingThresholdTargets

/-! # A primorial upper bound on the number of recoverable markers at fixed depth -/

namespace RokickiConstant.ErdosPrimeSeries

/-- An aligned interval of width M with no primes, valid even at M = 1. -/
theorem primeCounting_primorial_bin (M : ℕ) (hM : 0 < M) :
    ((primorial (2 * M) + 1) * M).primeCounting =
      ((primorial (2 * M) + 2) * M).primeCounting := by
  let P := primorial (2 * M)
  have hP : 0 < P := primorial_pos _
  have aux (i : ℕ) (hi : i ≤ M) :
      (P * M + M + i).primeCounting = (P * M + M).primeCounting := by
    induction i with
    | zero => simp
    | succ i ih =>
      let t := M + i + 1
      have ht : t ≠ 1 := by dsimp [t]; omega
      have hq := Nat.minFac_prime ht
      have hd : t.minFac ∣ P := hq.dvd_primorial_iff.mpr
        ((Nat.minFac_le (by omega)).trans (by dsimp [t]; omega))
      have hd' : t.minFac ∣ P * M + t :=
        dvd_add (dvd_mul_of_dvd_left hd _) (Nat.minFac_dvd _)
      have hn : ¬ (P * M + t).Prime := by
        intro hp
        have he := (Nat.dvd_prime hp).mp hd'
        have hl := Nat.minFac_le (n := t) (by omega)
        have hm : 0 < P * M := Nat.mul_pos hP hM
        rcases he with he | he <;> have := hq.two_le <;> omega
      calc
        _ = (P * M + M + i).primeCounting := by
          apply Nat.count_succ_eq_count
          simpa [t, Nat.add_assoc] using hn
        _ = _ := ih (by omega)
  simpa [P, Nat.add_mul, Nat.two_mul, Nat.add_assoc] using (aux M le_rfl).symm

/-- Even if no earlier carry interferes, the aligned empty bin forces a duplicate. -/
theorem threshold_primorial_collision (k : ℕ) :
    let j := primorial (2 * 2 ^ k)
    thresholdIndex k j = thresholdIndex k (j + 1) := by
  exact primeCounting_primorial_bin _ (by positivity)

/-- Every fixed depth has a first failed marker, bounded exponentially in the bin width. -/
theorem decodingHorizon_spec (k : ℕ) :
    exactDecodingHorizon k (decodingHorizon k) ∧
      decodingHorizon k ≤ primorial (2 * 2 ^ k) + 1 ∧
      decodingHorizon k ≤ 4 ^ (2 * 2 ^ k) + 1 := by
  classical
  let j := primorial (2 * 2 ^ k)
  have hf : ¬ decodesThrough k (j + 1) := by
    intro h
    have hlt := h.1 (show j ∈ Set.Iic (j + 1) by simp)
      (show (j + 1 : ℕ) ∈ Set.Iic (j + 1) by simp) (Nat.lt_succ_self j)
    exact hlt.ne (threshold_primorial_collision k)
  have he : ∃ t, ¬ decodesThrough k t := ⟨_, hf⟩
  have hfind : decodingHorizon k = Nat.find he := by simp [decodingHorizon, he]
  rw [hfind]
  have hb := Nat.find_min' he hf
  exact ⟨⟨fun i hi ↦ not_not.mp (Nat.find_min he hi), Nat.find_spec he⟩, hb,
    hb.trans (Nat.succ_le_succ (primorial_le_four_pow _))⟩

/-- A simultaneous decoding estimate bounds the exact horizon from below. -/
theorem decodingHorizon_grows_of_subexponentialThresholdDecoding
    (H : subexponentialThresholdDecoding) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in Filter.atTop,
      Real.exp (d * Real.sqrt k) < decodingHorizon k := by
  obtain ⟨d, hd, h⟩ := H
  refine ⟨d, hd, ?_⟩
  filter_upwards [h] with k hk
  exact lt_of_not_ge fun he ↦ (decodingHorizon_spec k).1.2 (hk _ he)

end RokickiConstant.ErdosPrimeSeries

