/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareContinuity
import research.external.EvenSquareMeasurable

/-! # Positive probability on every open subinterval of the unit interval -/

open MeasureTheory Filter Topology
namespace RokickiConstant.EvenSquares

theorem keep_infinite_residues {m : ℕ} (hm : 0 < m) :
    (Set.ofPred (keep (residues m))).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  let i := N + 2 * m + 1
  have h : 2 * m < oddPrime i := (show 2 * m < i by unfold i; omega).trans_le
    (oddPrime_strictMono.id_le i)
  have h3 := oddPrime_strictMono.monotone (Nat.zero_le i)
  rw [oddPrime_zero] at h3
  exact ⟨i, (keep_residues m i).mpr ⟨prime_oddPrime i, by omega,
    Or.inl (Nat.not_dvd_of_pos_of_lt (by omega) h)⟩, by unfold i; omega⟩

/-- Every relative open interval contains a value from an actual even exponent.
A whole finite residue cylinder then maps into that interval. -/
theorem biasMeasure_support (a b : ℝ) (ha : 0 ≤ a) (h : a < b) (hb : b ≤ 1) :
    0 < biasMeasure (Set.Ioo a b) := by
  obtain ⟨t, hd, ht, hl, hu⟩ := dense_probabilities a b ha h hb
  obtain ⟨m, rfl⟩ := dvd_trans (by decide : 2 ∣ 4) hd
  have hm : 0 < m := by omega
  have hi : readStream (residues m) ∈ Set.Ioo a b := by
    rw [readStream_residues hm]; exact ⟨hl, hu⟩
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hi)
  obtain ⟨n, hn⟩ := (readStream_close (keep_infinite_residues hm) hε).exists
  rw [biasMeasure, Measure.map_apply readStream_measurable measurableSet_Ioo]
  refine lt_of_lt_of_le ?_ (measure_mono (s := {ω | initial n ω = initial n (residues m)}) ?_)
  · rw [initial_singleton]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  · intro ω hω
    exact he (hn ω (Eq.symm hω))

end RokickiConstant.EvenSquares
