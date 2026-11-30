/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenFailureRanks
import research.external.SexticLeastValuesTargets
import research.external.LeastOddPrimeRank

/-! # Identifying power-test ranks with the genuine least nonresidues -/

open Filter Erdos980 RokickiConstant.EvenPowerRanks
open scoped Topology
namespace RokickiConstant.SexticNonresidue

private theorem square_of_sixth {P : ℕ} {x y : ZMod P} (h : x^6 = y) :
    ∃ a : ZMod P, a^2 = y := ⟨x^3, by rwa [← pow_mul]⟩

private theorem actualEligible {P : ℕ} (h : eligible P) : Erdos980.Eligible 6 P :=
  ⟨h.1,h.2.1⟩

private theorem quadraticEligible {P : ℕ} (h : eligible P) : Erdos980.Eligible 2 P :=
  ⟨h.1,(actualEligible h).2.of_dvd (by decide : 2 ∣ 6)⟩

private theorem two_square {P : ℕ} (h : eligible P) : ∃ a : ZMod P, a^2 = 2 := by
  obtain ⟨a,ha⟩ := h.2.2
  exact square_of_sixth ha

theorem quadratic_rank_iff {P t : ℕ} (h : eligible P) :
    rankFailure 2 t P ↔ leastKthPowerNonresidue 2 P = oddPrime t :=
  PrimePowerRanks.powerRank_iff (by decide) (quadraticEligible h) (two_square h)

theorem joint_rank_iff {P t : ℕ} (h : eligible P) :
    rankFailure 6 t P ↔ leastKthPowerNonresidue 6 P = oddPrime t ∧
      leastKthPowerNonresidue 2 P = oddPrime t := by
  rw [← PrimePowerRanks.powerRank_iff (by decide : 2 ≤ 6) (actualEligible h) h.2.2,
    ← quadratic_rank_iff h]
  constructor
  · intro ht
    refine ⟨⟨ht.1,ht.2.1,?_⟩,⟨?_,ht.2⟩⟩
    · rintro ⟨a,ha⟩; exact ht.2.2 (square_of_sixth ha)
    · intro i
      exact ⟨(ht.1 i).1,isSquare_of_unitPower (by decide : 2 ∣ 6) (ht.1 i)⟩
  · rintro ⟨hb,hq⟩
    exact ⟨hb.1,hq.2⟩

theorem exists_quadratic_rank {P : ℕ} (h : eligible P) :
    ∃ t, leastKthPowerNonresidue 2 P = oddPrime t :=
  PrimePowerRanks.exists_odd_rank (by decide) (quadraticEligible h) (two_square h)

theorem ordered_failures {P : ℕ} (h : eligible P) :
    leastKthPowerNonresidue 6 P ≤ leastKthPowerNonresidue 2 P := by
  have ht := leastKthPowerNonresidue_spec (by decide) (quadraticEligible h)
  apply leastKthPowerNonresidue_minimal (by decide : 2 ≤ 6) (actualEligible h)
  refine ⟨ht.1,?_⟩
  rintro ⟨a,ha⟩
  exact ht.2 (square_of_sixth ha)

end RokickiConstant.SexticNonresidue
