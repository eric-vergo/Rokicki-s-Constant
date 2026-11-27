/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseFifteenthsWord

/-! # A finite prime-word certificate for denominator fifteen -/

namespace RokickiConstant.CrossBase

private theorem primeDigitAt (n p : ℕ) (hp : Nat.Prime p) (hc : Nat.count Nat.Prime p = n + 1) :
    Real.rokickiDigit n = if p % 4 = 3 then 1 else 0 := by
  rw [Real.rokickiDigit, ← hc, Nat.nth_count hp]

private def shortPrimeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 29).all (fun m ↦ decide (m < 2 ∨ n ≤ m ∨ n % m ≠ 0))

private theorem shortPrimeTest_eq {n : ℕ} (hn : n < 29 ^ 2) :
    decide n.Prime = shortPrimeTest n := by
  apply Bool.eq_iff_iff.mpr
  simp only [shortPrimeTest, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range]
  constructor
  · intro hp
    refine ⟨hp.two_le, fun m _ ↦ ?_⟩
    by_cases hm : m < 2
    · exact .inl hm
    by_cases hm' : n ≤ m
    · exact .inr (.inl hm')
    exact .inr (.inr fun h ↦ Nat.prime_def_lt'.mp hp |>.2 m (by omega) (by omega)
      (Nat.dvd_of_mod_eq_zero h))
  · rintro ⟨hn2, hall⟩
    by_contra h
    have hsq := Nat.minFac_sq_le_self (n := n) (by omega) h
    have hlt : n.minFac < 29 := by nlinarith
    have hmin := (Nat.minFac_prime (n := n) (by omega)).two_le
    have hsmall := (Nat.not_prime_iff_minFac_lt hn2).mp h
    have hrem := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    rcases hall _ hlt with hh | hh | hh <;> omega

private theorem count_short {p : ℕ} (hp : p ≤ 29 ^ 2) :
    Nat.count Nat.Prime p = ((List.range p).filter shortPrimeTest).length := by
  have h := List.filter_congr (l := List.range p) fun j hj ↦
    shortPrimeTest_eq (n := j) (lt_of_lt_of_le (List.mem_range.mp hj) hp)
  exact (List.countP_eq_length_filter ..).trans (congrArg List.length h)

-- Kernel evaluation counts all primes preceding each of the seven witnesses.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The seven successive odd primes from 769 through 821 give the word 0010010
starting at zero-based index 134. -/
theorem rokickiDigit_has0010010 : has0010010 Real.rokickiDigit 134 := by
  have h0 := primeDigitAt 134 769 (by norm_num) (by rw [count_short (by decide)]; decide + kernel)
  have h1 := primeDigitAt 135 773 (by norm_num) (by rw [count_short (by decide)]; decide + kernel)
  have h2 := primeDigitAt 136 787 (by norm_num) (by rw [count_short (by decide)]; decide + kernel)
  have h3 := primeDigitAt 137 797 (by norm_num) (by rw [count_short (by decide)]; decide + kernel)
  have h4 := primeDigitAt 138 809 (by norm_num) (by rw [count_short (by decide)]; decide + kernel)
  have h5 := primeDigitAt 139 811 (by norm_num) (by rw [count_short (by decide)]; decide + kernel)
  have h6 := primeDigitAt 140 821 (by norm_num) (by rw [count_short (by decide)]; decide + kernel)
  exact ⟨⟨h0, h1, h2, h3⟩, h3, h4, h5, h6⟩

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.rokickiDigit_has0010010
