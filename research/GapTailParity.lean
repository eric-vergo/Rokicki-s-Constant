/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapEntropyPhaseTargets
import research.GapCarryMean

/-! # The parity of the integer prime tail is a binary digit of the prime series -/

open Filter
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

private theorem odd_prime {n : ℕ} (hn : 0 < n) : Nat.nth Nat.Prime n % 2 = 1 := by
  have hp := Nat.nth_strictMono Nat.infinite_setOfPred_prime hn
  rw [Nat.nth_prime_zero_eq_two] at hp
  exact Nat.odd_iff.mp ((Nat.prime_nth_prime n).odd_of_ne_two hp.ne')

private theorem scaled (i : ℕ) :
    2^i * primeSeries = gapTail i + ((primePrefix i + Nat.nth Nat.Prime i : ℕ) : ℝ) := by
  rw [two_pow_mul_primeSeries,gapTail_eq,Nat.cast_add]
  ring

theorem parityDigitLaw_proof : parityDigitLaw := by
  intro i hi
  rw [scaled,Nat.floor_add_natCast (gapTail_positive i).le]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  rw [primePrefix]
  have := odd_prime (show 0 < i by omega)
  have := odd_prime (show 0 < i.succ by omega)
  omega

private theorem parity_shift {a t : ℕ}
    (h : Int.fract (2^(a+t)*primeSeries) = Int.fract (2^a*primeSeries)) (i : ℕ) (hi : a+2 ≤ i) :
    ⌊gapTail (i+t)⌋₊ % 2 = ⌊gapTail i⌋₊ % 2 := by
  obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp h
  rw [parityDigitLaw_proof _ (by omega),parityDigitLaw_proof _ (by omega)]
  have pos (n : ℕ) : 0 ≤ 2^n*primeSeries := by
    rw [scaled]
    exact add_nonneg (gapTail_positive n).le (Nat.cast_nonneg _)
  let k := i-(a+1)
  have he : 2^(i+t)*primeSeries = 2^i*primeSeries + ((2*(2^k*z):ℤ):ℝ) := by
    rw [← sub_eq_iff_eq_add']
    push_cast
    rw [show i+t = a+t+(k+1) by omega,show i = a+(k+1) by omega,pow_add _ (a+t),pow_add _ a (k+1),pow_succ]
    linear_combination (2*2^k) * hz
  have hc : (⌊2^(i+t)*primeSeries⌋₊:ℤ) = (⌊2^i*primeSeries⌋₊:ℤ) + 2*(2^k*z) := by
    rw [Int.natCast_floor_eq_floor (pos _),Int.natCast_floor_eq_floor (pos _),he,
      Int.floor_add_intCast]
  omega

theorem rational_phase (hq : ¬Irrational primeSeries) :
    ∃ t : ℕ, 0 < t ∧ ∀ᶠ N : ℕ in atTop, ∀ i ≥ N, ∀ j ≥ N, i%t = j%t →
      ⌊gapTail i⌋₊ % 2 = ⌊gapTail j⌋₊ % 2 := by
  obtain ⟨a,b,hab,he⟩ : ∃ a b : ℕ, a < b ∧
      Int.fract (2^b*primeSeries) = Int.fract (2^a*primeSeries) := by
    by_contra! h
    apply hq
    rw [irrational_iff_infinite_range_fract]
    refine Set.infinite_range_of_injective fun i j hij ↦ ?_
    rcases lt_trichotomy i j with h'|h'|h'
    · exact (h i j h' hij.symm).elim
    · exact h'
    · exact (h j i h' hij).elim
  let t := b-a
  have ht : a+t=b := Nat.add_sub_of_le hab.le
  rw [← ht] at he
  have hp (i : ℕ) (hi : a+2 ≤ i) (n : ℕ) :
      ⌊gapTail (i+t*n)⌋₊ % 2 = ⌊gapTail i⌋₊ % 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,← add_assoc,parity_shift he _ (by omega),ih]
  refine ⟨t,by omega,?_⟩
  filter_upwards [eventually_ge_atTop (a+2)] with N hn i hi j hj h
  rw [← hp i (hn.trans hi) (j/t),← hp j (hn.trans hj) (i/t)]
  have := Nat.mod_add_div i t
  have := Nat.mod_add_div j t
  rw [show i+t*(j/t) = j+t*(i/t) by omega]

end RokickiConstant.GapCarry
