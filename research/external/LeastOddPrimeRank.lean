/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import ErdosProblems.Erdos980.GoodPrimeBridge
import RokickiConstant.Defs

/-! # Genuine least power nonresidues indexed by odd primes -/

open Erdos980
namespace RokickiConstant.PrimePowerRanks

/-- First failure of the kth-power test in the zero-indexed odd-prime list. -/
def powerRank (k t P : ℕ) : Prop :=
  (∀ i : Fin t, (¬ P ∣ oddPrime i) ∧ ∃ a : ZMod P, a^k = oddPrime i) ∧
    (¬ P ∣ oddPrime t) ∧ ¬ ∃ a : ZMod P, a^k = oddPrime t

/-- Equality with the genuine least nonresidue, after the initial prime two passes. -/
theorem powerRank_iff {k t P : ℕ} (hk : 2 ≤ k) (hP : Erdos980.Eligible k P)
    (htwo : ∃ a : ZMod P, a^k = 2) :
    powerRank k t P ↔ leastKthPowerNonresidue k P = oddPrime t := by
  have H := GoodPrimeBridge.kthPowerResiduePattern_iff_leastKthPowerNonresidue
    (j := t+1) hk hP
  constructor
  · rintro ⟨hpre,_,hfail⟩
    apply H.mp
    refine ⟨?_,hfail⟩
    rintro (i|i) hi
    · simpa [rationalPrime,Nat.nth_prime_zero_eq_two] using htwo
    · exact (hpre ⟨i,by omega⟩).2
  · intro he
    have hp := leastKthPowerNonresidue_lt hk hP
    rw [he] at hp
    obtain ⟨hs,hn⟩ := H.mpr he
    refine ⟨fun i ↦ ⟨?_,hs (i.val+1) (by have := i.isLt; omega)⟩,?_,hn⟩
    · exact Nat.not_dvd_of_pos_of_lt (oddPrime_pos _) ((oddPrime_strictMono i.isLt).trans hp)
    · exact Nat.not_dvd_of_pos_of_lt (oddPrime_pos _) hp

/-- The least nonresidue has an odd-prime rank when two passes the initial test. -/
theorem exists_odd_rank {k P : ℕ} (hk : 2 ≤ k) (h : Erdos980.Eligible k P)
    (htwo : ∃ a : ZMod P, a^k = 2) :
    ∃ t, leastKthPowerNonresidue k P = oddPrime t := by
  let m := leastKthPowerNonresidue k P
  have hp := leastKthPowerNonresidue_prime hk h
  have hm : m ≠ 2 := by
    intro he
    have hs := (leastKthPowerNonresidue_spec hk h).2
    change leastKthPowerNonresidue k P = 2 at he
    exact hs (by rw [he]; exact htwo)
  have H : Nat.nth Nat.Prime (Nat.count Nat.Prime m) = m := Nat.nth_count hp
  cases e : Nat.count Nat.Prime m with
  | zero => rw [e,Nat.nth_prime_zero_eq_two] at H; exact (hm H.symm).elim
  | succ t => exact ⟨t,by rw [e] at H; exact H.symm⟩

end RokickiConstant.PrimePowerRanks
