/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeSeriesCertificate
import Mathlib.Data.Nat.Prime.Factorial

/-! # Rational enclosures of weighted prime gaps from a local prime window -/

open RokickiConstant.ErdosTailOrbit

namespace RokickiConstant.GapTailWitness

/-- A prime at which the excess over six lies in a given open cell of width 10⁻¹². -/
def witness (p cell : ℕ) : Prop :=
  p.Prime ∧ gapTail (Nat.count Nat.Prime p) - 6 ∈
    Set.Ioo ((cell : ℝ) / 10 ^ 12) ((cell + 1 : ℝ) / 10 ^ 12)

/-- The closest positive excess in the numerical census of starts below one hundred million.
The proposition concerns this individual witness. -/
def censusWitness : Prop := witness 79244741 16868224

/-- At the prime 196,447,033 the gap tail exceeds six by between
0.000004888356 and 0.000004888357. -/
def witness196447033 : Prop := witness 196447033 4888356

/-- Count and weighted binary numerator of the primes in the half-open interval [s,s+d). -/
def primeWindow (s : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | d + 1 =>
    let (k, A) := primeWindow s d
    if (s + d).Prime then (k + 1, 2 * A + s + d) else (k, A)

open RokickiConstant.ErdosPrimeSeries

/-- Exact decomposition of the shifted series across a local interval of integers. -/
theorem primeWindow_spec (s d : ℕ) :
    2 ^ (primeWindow s d).1 * primeTail (Nat.count Nat.Prime s) =
      (primeWindow s d).2 + primeTail (Nat.count Nat.Prime (s + d)) := by
  induction d with
  | zero => simp [primeWindow]
  | succ d ih =>
    by_cases hp : (s + d).Prime
    · rw [primeWindow, show s + d.succ = (s + d) + 1 by omega, Nat.count_succ]
      simp only [hp, ite_true, pow_succ, Nat.cast_add]
      rw [primeTail_succ, Nat.nth_count hp]
      push_cast
      linarith
    · rw [primeWindow, show s + d.succ = (s + d) + 1 by omega, Nat.count_succ]
      simpa only [hp, ite_false, Nat.add_zero] using ih


private theorem prefix_div_pow (m : ℕ) :
    (∑ n ∈ Finset.range m, (Nat.nth Nat.Prime n : ℝ) / 2 ^ (n + 1)) =
      (primePrefix m : ℝ) / 2 ^ m := by
  induction m with
  | zero => simp [primePrefix]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, primePrefix, pow_succ]
    push_cast
    field_simp

/-- A quadratic upper bound for the tail at a zero-based prime index. -/
theorem primeTail_le (i : ℕ) :
    primeTail i ≤ 16 * (((i : ℝ) + 4) ^ 2 + 2 * (i + 4) + 3) := by
  rcases i with _ | k
  · rw [primeTail_zero]
    norm_num
    linarith [primeSeries_mem_Ioo_three_four.2]
  · have h := (primeSeries_sub_prefix k).2
    rw [prefix_div_pow] at h
    have hpow : (0 : ℝ) < 2 ^ (k + 1) := by positivity
    have h' := mul_le_mul_of_nonneg_left h hpow.le
    rw [mul_sub, mul_div_cancel₀ _ hpow.ne', mul_div_cancel₀ _ hpow.ne',
      two_pow_mul_primeSeries] at h'
    push_cast
    nlinarith only [h', Nat.cast_nonneg (α := ℝ) k]

/-- Integer inequalities on the local weighted numerator certify an open cell, including
the omitted infinite tail. No evaluation of the starting prime's global index is required. -/
theorem witness_of_window {p d k A cell : ℕ} (hp : p.Prime) (hw : primeWindow p d = (k, A))
    (hlo : 10 ^ 12 * (p + 6) * 2 ^ k + cell * 2 ^ k < 10 ^ 12 * A)
    (hhi : 10 ^ 12 * (A + 16 * ((p + d + 4) ^ 2 + 2 * (p + d + 4) + 3)) <
      10 ^ 12 * (p + 6) * 2 ^ k + (cell + 1) * 2 ^ k) : witness p cell := by
  refine ⟨hp, ?_⟩
  rw [gapTail_eq, Nat.nth_count hp]
  have he := primeWindow_spec p d
  rw [hw] at he
  simp only at he
  let i := Nat.count Nat.Prime (p + d)
  have h₀ : 0 ≤ primeTail i := tsum_nonneg fun j ↦ by positivity
  have hi : (i : ℝ) ≤ p + d := by exact_mod_cast Nat.count_le Nat.Prime
  have hu := primeTail_le i
  have htop : primeTail i ≤ 16 * (((p : ℝ) + d + 4) ^ 2 + 2 * (p + d + 4) + 3) :=
    hu.trans (by gcongr)
  change (2 : ℝ) ^ k * primeTail _ = A + primeTail i at he
  have hl : (10 : ℝ)^12 * (p + 6) * 2^k + cell * 2^k < 10^12 * A := by exact_mod_cast hlo
  have hh : (10 : ℝ)^12 * (A + 16 * ((p + d + 4)^2 + 2*(p+d+4)+3)) <
      10^12 * (p+6) * 2^k + (cell+1) * 2^k := by exact_mod_cast hhi
  constructor
  · apply lt_of_mul_lt_mul_left (a := (2 : ℝ)^k) _ (by positivity)
    apply lt_of_mul_lt_mul_left (a := (10 : ℝ)^12) _ (by positivity)
    linarith only [he, hl, h₀]
  · apply lt_of_mul_lt_mul_left (a := (2 : ℝ)^k) _ (by positivity)
    apply lt_of_mul_lt_mul_left (a := (10 : ℝ)^12) _ (by positivity)
    linarith only [he, hh, htop]

/-- Test primality in a short interval above `K` by removing the factors of `K!`. -/
private theorem prime_iff_coprime_factorial {x K : ℕ} (hK : 1 ≤ K)
    (hx : K < x) (hu : x < (K + 1) ^ 2) : x.Prime ↔ x.Coprime K.factorial := by
  constructor
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr fun hd ↦ (Nat.not_le_of_lt hx) (hp.dvd_factorial.mp hd)
  · intro hc
    by_contra hp
    have hmin := Nat.minFac_sq_le_self (by omega : 0 < x) hp
    have hk : x.minFac ≤ K := by
      by_contra! hh
      have := Nat.pow_le_pow_left (show K + 1 ≤ x.minFac by omega) 2
      omega
    have hprime := Nat.minFac_prime (by omega : x ≠ 1)
    exact hprime.coprime_iff_not_dvd.mp (hc.of_dvd_left (Nat.minFac_dvd x))
      (Nat.dvd_factorial hprime.pos hk)

/-- Evaluate the local numerator using a precomputed integer whose prime divisors sieve the interval. -/
private def sievedWindow (s F : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | d + 1 =>
    let v := sievedWindow s F d
    if (s + d).Coprime F then (v.1 + 1, 2 * v.2 + s + d) else v

private theorem primeWindow_eq_sieved {s d K : ℕ} (hK : 1 ≤ K) (hs : K < s)
    (hd : s + d ≤ (K + 1) ^ 2) : primeWindow s d = sievedWindow s K.factorial d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [primeWindow, sievedWindow, ih (by omega)]
    have he := prime_iff_coprime_factorial hK (by omega : K < s + d) (by omega : s + d < (K + 1) ^ 2)
    cases sievedWindow s K.factorial d
    simp only [he]

/-- Check the complete local witness with integer arithmetic and the factorial sieve. -/
private theorem witness_of_sieve {p d K cell : ℕ} (hK : 1 ≤ K) (hs : K < p)
    (hd : p + d ≤ (K + 1) ^ 2) (hp : p < (K + 1) ^ 2 ∧ p.Coprime K.factorial)
    (bounds : let v := sievedWindow p K.factorial d
      10 ^ 12 * (p + 6) * 2 ^ v.1 + cell * 2 ^ v.1 < 10 ^ 12 * v.2 ∧
      10 ^ 12 * (v.2 + 16 * ((p + d + 4) ^ 2 + 2 * (p + d + 4) + 3)) <
        10 ^ 12 * (p + 6) * 2 ^ v.1 + (cell + 1) * 2 ^ v.1) : witness p cell :=
  witness_of_window ((prime_iff_coprime_factorial hK hs hp.1).mpr hp.2)
    (primeWindow_eq_sieved hK hs hd) bounds.1 bounds.2

set_option maxRecDepth 100000 in
/-- The four distinct starting primes in the five census rows through 10⁸, each with its certified
open interval of width 10⁻¹². -/
theorem censusWitnesses : witness 9199 5222513238 ∧ witness 44491 326541707 ∧
    witness 994559 28541846 ∧ censusWitness := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply witness_of_sieve (d := 775) (K := 100) <;> decide +kernel
  · apply witness_of_sieve (d := 1063) (K := 220) <;> decide +kernel
  · apply witness_of_sieve (d := 1491) (K := 1000) <;> decide +kernel
  · apply witness_of_sieve (d := 2107) (K := 9000) <;> decide +kernel

/-- At the prime 79,244,741 the excess over six is strictly between
0.000016868224 and 0.000016868225. -/
theorem censusWitness_proof : censusWitness := censusWitnesses.2.2.2

set_option maxRecDepth 100000 in
/-- Certifies the positive excess at the minimizing prime below 200,000,000. -/
theorem witness196447033_proof : witness196447033 := by
  apply witness_of_sieve (d := 2470) (K := 14017) <;> decide +kernel

set_option maxRecDepth 100000 in
/-- The two ends of the 64-gap modular block based at 994471 have independently
certified enclosures from their local prime windows. -/
theorem modularBlockEndpoints :
    witness 994471 13000001783865 ∧ witness 995377 1693609400701 := by
  constructor
  · apply witness_of_sieve (d := 1153) (K := 1000) <;> decide +kernel
  · apply witness_of_sieve (d := 1187) (K := 1000) <;> decide +kernel

end RokickiConstant.GapTailWitness

#print axioms RokickiConstant.GapTailWitness.censusWitnesses
#print axioms RokickiConstant.GapTailWitness.censusWitness_proof
#print axioms RokickiConstant.GapTailWitness.witness196447033_proof
