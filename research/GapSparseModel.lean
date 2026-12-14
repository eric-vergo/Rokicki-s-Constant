/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapCandidate
import research.GapCount
import research.GapInterval
import research.GapSchedule

/-! # Sparse replacements preserving all fixed bounded gap patterns -/

open Filter
namespace RokickiConstant.GapModel
open Schedule Schedule.Partition

theorem sparseModelLaw_proof : sparseModelLaw := by
  intro M N h hm hh
  obtain ⟨S⟩ := scheduleLaw_proof M N h hm hh
  obtain ⟨P⟩ := partitionLaw_proof S
  obtain ⟨C, hC, hc⟩ := countLaw_proof P
  obtain ⟨n₀, hn⟩ := eventually_atTop.mp hc
  obtain ⟨hr, hv⟩ := candidateLaw_proof P
  have hA (n : ℕ) : S.amplitude n ≤ 2 * primes n :=
    ((S.amplitude_bound n).trans (S.ceiling_prime n)).trans (by omega)
  have hpos : ∃ i, 0 < S.amplitude i :=
    ⟨S.cut 0, Nat.zero_lt_of_lt (threshold_lt_amplitude le_rfl)⟩
  obtain ⟨a,b,hab,ht⟩ := intervalLaw_proof P.Candidate P.baseline S.amplitude
    P.baseline_bound hA S.amplitude_mono hpos hr
  refine ⟨S.ceiling, C, a, b, n₀, S.ceiling_le, S.ceiling_mono, S.ceiling_grow,
    S.ceiling_bounds, hC, hab, ?_⟩
  intro y hy
  obtain ⟨x, hx, hsum⟩ := ht y hy
  exact ⟨x, (hv x hx).1 y hsum, (hv x hx).2, fun n hne ↦ hn n hne x hx⟩

end RokickiConstant.GapModel
