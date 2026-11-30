/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.DyadicFailureRanks
import research.external.LeastOddPrimeRank

/-! # Identifying power-test ranks with the genuine least nonresidues -/

open Filter Erdos980
open scoped Topology
namespace RokickiConstant.DyadicNonresidue

private theorem two_le_pow {k : ℕ} (hk : 1 ≤ k) : 2 ≤ 2^k :=
  show 2^1 ≤ 2^k from Nat.pow_le_pow_right (by decide) hk

private theorem square_of_power {k : ℕ} (hk : 0 < k) {P : ℕ} {x y : ZMod P}
    (h : x^(2^k) = y) : ∃ a : ZMod P, a^2 = y := by
  cases k with
  | zero => omega
  | succ k => exact ⟨x^(2^k), by rw [← pow_mul, ← pow_succ]; exact h⟩

private theorem actualEligible {k P : ℕ} (hk : 1 ≤ k) (h : eligibleAt k P) :
    Erdos980.Eligible (2^k) P := by
  refine ⟨h.1,?_⟩
  change P % (2^k) = 1 % _
  rw [Nat.mod_eq_of_lt (two_le_pow hk)]
  exact h.2.1

private theorem quadraticEligible {k P : ℕ} (hk : 1 ≤ k) (h : eligibleAt k P) :
    Erdos980.Eligible 2 P :=
  ⟨h.1, (actualEligible hk h).2.of_dvd (show 2^1 ∣ 2^k from pow_dvd_pow 2 hk)⟩

private theorem two_square {k P : ℕ} (hk : 1 ≤ k) (h : eligibleAt k P) :
    ∃ a : ZMod P, a^2 = 2 := by
  obtain ⟨a,ha⟩ := h.2.2
  exact square_of_power hk ha

theorem quadratic_rank_iff {k P t : ℕ} (hk : 1 ≤ k) (h : eligibleAt k P) :
    rankFailure 1 t P ↔ leastKthPowerNonresidue 2 P = oddPrime t :=
  PrimePowerRanks.powerRank_iff (by decide) (quadraticEligible hk h) (two_square hk h)

theorem joint_rank_iff {k P t : ℕ} (hk : 1 ≤ k) (h : eligibleAt k P) :
    rankFailure k t P ↔ leastKthPowerNonresidue (2^k) P = oddPrime t ∧
      leastKthPowerNonresidue 2 P = oddPrime t := by
  rw [← PrimePowerRanks.powerRank_iff (two_le_pow hk) (actualEligible hk h) h.2.2,
    ← quadratic_rank_iff hk h]
  constructor
  · intro ht
    refine ⟨⟨ht.1,ht.2.1,?_⟩,⟨?_,ht.2⟩⟩
    · rintro ⟨a,ha⟩; exact ht.2.2 (square_of_power hk ha)
    · intro i
      exact ⟨(ht.1 i).1,isSquare_of_unitPower hk (ht.1 i)⟩
  · rintro ⟨hb,hq⟩
    exact ⟨hb.1,hq.2⟩

theorem exists_quadratic_rank {k P : ℕ} (hk : 1 ≤ k) (h : eligibleAt k P) :
    ∃ t, leastKthPowerNonresidue 2 P = oddPrime t :=
  PrimePowerRanks.exists_odd_rank (by decide) (quadraticEligible hk h) (two_square hk h)

theorem ordered_failures {k P : ℕ} (hk : 1 ≤ k) (h : eligibleAt k P) :
    leastKthPowerNonresidue (2^k) P ≤ leastKthPowerNonresidue 2 P := by
  have ht := leastKthPowerNonresidue_spec (by decide) (quadraticEligible hk h)
  apply leastKthPowerNonresidue_minimal (two_le_pow hk) (actualEligible hk h)
  refine ⟨ht.1,?_⟩
  rintro ⟨a,ha⟩
  exact ht.2 (square_of_power hk ha)

end RokickiConstant.DyadicNonresidue
