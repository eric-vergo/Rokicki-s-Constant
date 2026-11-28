/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.AdaptivePredictionBound

/-! # The prime-query strategy attains the optimum over all adaptive rational tests -/

open Filter Finset Real
open scoped Topology
namespace RokickiConstant.PNT.AdaptivePrediction

/-- The rational-unit label of the j-th odd prime. -/
noncomputable def primeQuery (j : ℕ) : ℚˣ := Units.mk0 (oddPrime j : ℚ)
  (by exact_mod_cast (oddPrime_pos j).ne')

/-- Ask consecutive odd primes until the first nonsquare, and use the next prime's
class if all queries returned square. -/
noncomputable def primeStrategy (j : ℕ) : (n : ℕ) → Tree ℚˣ n
  | 0 => .leaf (decide (oddPrime j % 4 = 3))
  | n+1 => .query (primeQuery j) (primeStrategy (j+1) n) (.leaf (decide (oddPrime j % 4 = 3)))

private theorem primeQuery_square (j p : ℕ) (hp : p.Prime) :
    rationalSquare (primeQuery j) p = true ↔ IsSquare (oddPrime j : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  simp [rationalSquare,primeQuery,dite_eq_left hp]

private theorem primeStrategy_run {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2) (j n : ℕ)
    (hj : j+1 ≤ leastNonresidueIndex p) :
    (primeStrategy j n).run (fun q ↦ rationalSquare q p) = true ↔
      min (leastNonresidue p) (oddPrime (j+n)) % 4 = 3 := by
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hl : oddPrime j ≤ leastNonresidue p := by
    rw [← nth_leastNonresidueIndex hp₂]; exact hm.monotone hj
  induction n generalizing j with
  | zero => simp [primeStrategy,Tree.run,min_eq_right hl]
  | succ n ih =>
    simp only [primeStrategy,Tree.run]
    split_ifs with hs
    · have hlt : oddPrime j < leastNonresidue p := by
        refine lt_of_le_of_ne hl ?_
        intro he
        have h := (primeQuery_square j p Fact.out).mp hs
        rw [he] at h
        exact not_isSquare_leastNonresidue hp₂ h
      rw [← nth_leastNonresidueIndex hp₂] at hlt
      have hi : j+1 < leastNonresidueIndex p := hm.lt_iff_lt.mp hlt
      simpa only [show j + (n+1) = j+1+n by omega] using ih (j+1) (by omega) (by
        rw [← nth_leastNonresidueIndex hp₂]; exact hm.monotone (by omega : j+1+1 ≤ _))
    · have hns : ¬ IsSquare (oddPrime j : ZMod p) := fun h ↦ hs ((primeQuery_square j p Fact.out).mpr h)
      have he := le_antisymm (leastNonresidue_le (oddPrime_pos j) hns) hl
      rw [he,min_eq_left (oddPrime_strictMono.monotone (by omega))]
      simp

/-- The actual limiting error of the attaining tree, using only the first n odd primes. -/
theorem tendsto_primeStrategy (n : ℕ) : Tendsto (error (primeStrategy 0 n)) atTop (𝓝 (optimalError n)) := by
  have h := hasPrimeDensity_eligible.of_tendsto_div (by norm_num) (tendsto_disagreement_optimalRule n)
  have h' := h.congr_finite (Q := fun p ↦ 2 < p ∧ 2 < leastNonresidue p ∧
    ((primeStrategy 0 n).run (fun q ↦ rationalSquare q p) = true ↔ ¬leastNonresidue p%4=3))
    (predictionExceptions n) (fun p hp hout ↦ by
      let : Fact p.Prime := ⟨hp⟩
      refine and_congr_right fun hp₂ ↦ and_congr_right fun hℓ ↦ ?_
      have hidx : 0 < leastNonresidueIndex p := by
        by_contra! H
        have h₀ := nth_leastNonresidueIndex (p := p) (by omega)
        rw [show leastNonresidueIndex p = 0 by omega,Nat.nth_prime_zero_eq_two] at h₀
        omega
      rw [optimalRule_mod_iff hp (not_dvd_predictionModulus hp hout),
        primeStrategy_run (by omega) 0 n (by omega),zero_add])
  have ht := h'.tendsto_div hasPrimeDensity_eligible (by norm_num)
  rwa [mul_div_cancel_right₀ _ (by norm_num : (1/2:ℝ) ≠ 0)] at ht

/-- Sharp threshold over deterministic depth-bounded adaptive rational square queries. -/
theorem sharpAdaptive_proof : sharpAdaptive := fun n ↦
  ⟨fun t _ hb ↦ eventually_lt_error t hb, ⟨primeStrategy 0 n,tendsto_primeStrategy n⟩⟩

/-- Every label in the attaining tree is one of the designated odd primes. -/
theorem primeStrategy_labels (j n : ℕ) (q : ℚˣ) (hq : q ∈ (primeStrategy j n).labels) :
    ∃ i, j ≤ i ∧ i < j+n ∧ q = primeQuery i := by
  classical
  induction n generalizing j with
  | zero => simp [primeStrategy,Tree.labels] at hq
  | succ n ih =>
    simp only [primeStrategy,Tree.labels,union_empty,mem_insert] at hq
    rcases hq with h | h
    · exact ⟨j,le_rfl,by omega,h⟩
    · obtain ⟨i,hl,hr,hi⟩ := ih (j+1) h
      exact ⟨i,by omega,by omega,hi⟩

/-- Restricting the competitors and the attaining strategy to odd-prime queries
preserves the same sharp asymptotic error. -/
theorem sharpAdaptive_prime (n : ℕ) :
    (∀ t : Tree ℚˣ n, (∀ q ∈ t.labels, ∃ i, q=primeQuery i) →
      ∀ b < optimalError n, ∀ᶠ X in atTop, b < error t X) ∧
    ∃ t : Tree ℚˣ n, (∀ q ∈ t.labels, ∃ i < n, q=primeQuery i) ∧
      Tendsto (error t) atTop (𝓝 (optimalError n)) := by
  refine ⟨fun t _ _ h ↦ eventually_lt_error t h,primeStrategy 0 n,?_,tendsto_primeStrategy n⟩
  intro q hq
  obtain ⟨i,_,hi,he⟩ := primeStrategy_labels _ _ _ hq
  exact ⟨i,by simpa using hi,he⟩

end RokickiConstant.PNT.AdaptivePrediction

#print axioms RokickiConstant.PNT.AdaptivePrediction.sharpAdaptive_proof

#print axioms RokickiConstant.PNT.AdaptivePrediction.sharpAdaptive_prime
