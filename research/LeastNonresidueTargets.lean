/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstantPNT.LeastNonresidue

/-! # Target statements for the distribution of the least quadratic nonresidue

The prime ranks in `atomLaw` start at zero, so the weight of rank `t` is `2⁻⁽ᵗ⁺¹⁾`.
The proofs below check the density theorems against these propositions. -/

open Filter Finset
open scoped Topology

namespace RokickiConstant.LeastNonresidueTargets

/-- For the odd prime moduli occurring in the counts, the least positive quadratic nonresidue. -/
noncomputable abbrev leastNonresidue := RokickiConstant.leastNonresidue

/-- Odd prime moduli below the strict cutoff for which the least nonresidue satisfies P. -/
noncomputable def count (P : ℕ → Prop) (X : ℕ) : ℕ := by
  classical
  exact ((range X).filter fun p ↦ p.Prime ∧ 2 < p ∧ P (leastNonresidue p)).card

def primeAndLeast : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → (leastNonresidue p).Prime ∧
    ¬ IsSquare ((leastNonresidue p : ℕ) : ZMod p) ∧
    ∀ a : ℕ, 0 < a → a < leastNonresidue p → IsSquare (a : ZMod p)

/-- The actual least-nonresidue construction satisfies the staged primality and minimality target. -/
theorem primeAndLeast_proof : primeAndLeast := by
  intro p hp hp₂
  let : Fact p.Prime := ⟨hp⟩
  have h : p ≠ 2 := by omega
  exact ⟨prime_leastNonresidue h, not_isSquare_leastNonresidue h,
    fun _ ha hlt ↦ isSquare_of_lt_leastNonresidue ha hlt⟩

def atomLaw : Prop := ∀ t : ℕ,
  Tendsto (fun X ↦ (count (· = Nat.nth Nat.Prime t) X : ℝ) / count (fun _ ↦ True) X)
    atTop (𝓝 ((1 / 2 : ℝ) ^ (t + 1)))

def conditionalLaw (A : ℕ → Prop) [DecidablePred A] : Prop :=
  Tendsto (fun X ↦ (count (fun r ↦ 2 < r ∧ A r) X : ℝ) / count (2 < ·) X) atTop
    (𝓝 (∑' n : ℕ, (if A (oddPrime n) then 1 else 0 : ℝ) / 2 ^ (n + 1)))

def originalDensity : Prop :=
  Tendsto (fun X ↦ (count (fun r ↦ r % 4 = 3) X : ℝ) / count (2 < ·) X)
    atTop (𝓝 Real.rokickiConstant)

def bitDensity : Prop := ∀ j : ℕ,
  Tendsto (fun X ↦ (count (fun r ↦ 2 < r ∧ r.testBit j) X : ℝ) / count (2 < ·) X)
    atTop (𝓝 (Real.primeBitCoordinate j))

/-- Conditioning on survival past N odd primes gives the actual normalized binary tail. -/
def tailDensity : Prop := ∀ N : ℕ,
  let cutoff := if N = 0 then 2 else oddPrime (N - 1)
  Tendsto (fun X ↦ (count (fun r ↦ cutoff < r ∧ r % 4 = 3) X : ℝ) / count (cutoff < ·) X)
    atTop (𝓝 (binaryTail Real.rokickiDigit N))

open PNT

private theorem count_eq_primeCount (A : ℕ → Prop) (X : ℕ) :
    count A X = primeCount (fun p ↦ 2 < p ∧ A (leastNonresidue p)) X := by
  classical
  apply congrArg Finset.card
  ext p
  simp [leastNonresidue]

/-- The fixed-rank density concerns the value of the actual least nonsquare. -/
theorem atomLaw_proof : atomLaw := by
  intro t
  refine (tendsto_leastNonresidueIndex t).congr fun X ↦ ?_
  simp only [count_eq_primeCount, and_true]
  congr 2
  apply primeCount_congr
  intro p hp
  refine and_congr_right fun h₂ ↦ ?_
  let : Fact p.Prime := ⟨hp⟩
  exact (leastNonresidueIndex_eq_iff (by omega) t).trans
    (leastNonresidue_eq_nth_iff (by omega) t).symm

/-- The eligible-prime law for any fixed set of odd-prime values. -/
theorem conditionalLaw_proof (A : ℕ → Prop) [DecidablePred A] : conditionalLaw A := by
  have h := tendsto_leastNonresidue_threshold 0 A
  unfold conditionalLaw
  simp only [count_eq_primeCount, Nat.nth_prime_zero_eq_two, Nat.add_zero] at h ⊢
  convert h using 2
  apply tsum_congr
  intro k
  change (if A (oddPrime k) then 1 else 0 : ℝ) / 2 ^ (k + 1) =
    (if A (oddPrime k) then (1 / 2 : ℝ) ^ (k + 1) else 0)
  split_ifs <;> simp

/-- The proportion in the original staged statement tends to Rokicki's constant. -/
theorem originalDensity_proof : originalDensity := by
  refine tendsto_leastNonresidue_mod_four.congr fun X ↦ ?_
  simp only [count_eq_primeCount]
  congr 2
  apply primeCount_congr
  intro p _
  refine and_congr_right fun _ ↦ ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  change RokickiConstant.leastNonresidue p % 4 = 3 at h
  omega

/-- All prime-bit coordinates, including the units bit, are conditional densities. -/
theorem bitDensity_proof : bitDensity := by
  intro j
  simpa only [count_eq_primeCount] using tendsto_leastNonresidue_testBit j

/-- At cutoff zero the excluded prime is two, and each later cutoff is the specified odd prime. -/
theorem tailDensity_proof : tailDensity := by
  intro N
  cases N with
  | zero => simpa only [ite_true, Nat.nth_prime_zero_eq_two, count_eq_primeCount] using
      tendsto_leastNonresidue_binaryTail 0
  | succ n => simpa only [Nat.succ_ne_zero, ite_false, Nat.add_one_sub_one, count_eq_primeCount,
      oddPrime] using tendsto_leastNonresidue_binaryTail (n + 1)

end RokickiConstant.LeastNonresidueTargets
