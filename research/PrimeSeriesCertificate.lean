/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.ErdosResidueCountermodel
import RokickiConstant.General.ErdosTailOrbit

/-! # A finite denominator certificate for the prime series

The 101 primes below 548 give a rational interval for the actual series in Erdős problem 251.
Its Farey neighbors give a lower bound for the denominator of any rational in the interval.
The mediant witnesses that this interval alone permits the stated minimum denominator.
Run `lake env lean research/PrimeSeriesCertificate.lean` to verify the prime prefix, infinite tail
and integer inequalities together.
-/

open Finset Real

namespace RokickiConstant.ErdosPrimeSeries

/-- The interval after retaining the initial prime and the first N odd primes. -/
theorem primeSeries_sub_prefix (N : ℕ) :
    primeSeries -
      (∑ n ∈ range (N + 1), (Nat.nth Nat.Prime n : ℝ) / 2 ^ (n + 1)) ∈
      Set.Ioc 0 (16 * (((N : ℝ) + 4) ^ 2 + 2 * (N + 4) + 3) / 2 ^ (N + 1)) := by
  let f (n : ℕ) : ℝ := (Nat.nth Nat.Prime n : ℝ) / 2 ^ (n + 1)
  let C : ℝ := N + 4
  let r : ℝ := 1 / 2
  have hr : ‖r‖ < 1 := by norm_num [r]
  have h₀ : HasSum (fun i : ℕ ↦ r ^ i) 2 := by
    convert hasSum_geometric_of_lt_one (r := r) (by norm_num [r]) (by norm_num [r]) using 1
    norm_num [r]
  have h₁ : HasSum (fun i : ℕ ↦ (i : ℝ) * r ^ i) 2 := by
    convert hasSum_coe_mul_geometric_of_norm_lt_one hr using 1
    norm_num [r]
  have h₂ : HasSum (fun i : ℕ ↦ (i : ℝ) ^ 2 * r ^ i) 6 := by
    convert hasSum_sq_mul_geometric_of_norm_lt_one hr using 1
    norm_num [r]
  let g (i : ℕ) : ℝ := (16 / 2 ^ (N + 2)) * ((i : ℝ) + C) ^ 2 * r ^ i
  have hg : HasSum g (16 * (C ^ 2 + 2 * C + 3) / 2 ^ (N + 1)) := by
    convert ((h₂.add (h₁.mul_left (2 * C))).add (h₀.mul_left (C ^ 2))).mul_left
      (16 / 2 ^ (N + 2)) using 1
    · funext i
      dsimp [g]
      ring
    · rw [pow_succ (2 : ℝ) (N + 1)]
      ring
  have hle (i : ℕ) : f (i + (N + 1)) ≤ g i := by
    have h := oddPrime_le_sq (i + N)
    push_cast at h
    have hp : Nat.nth Nat.Prime (i + (N + 1)) = oddPrime (i + N) := by
      simp [oddPrime, Nat.add_assoc]
    simp only [f, hp, g, C, r, one_div_pow]
    rw [show i + (N + 1) + 1 = (N + 2) + i by omega, pow_add]
    field_simp
    linarith
  have ht : Summable fun i : ℕ ↦ f (i + (N + 1)) :=
    Summable.of_nonneg_of_le (fun i ↦ by dsimp [f]; positivity) hle hg.summable
  have hpos := ht.tsum_pos (fun i ↦ by dsimp [f]; positivity) 0
    (by
      dsimp [f]
      positivity [Nat.Prime.pos (Nat.prime_nth_prime (0 + (N + 1)))])
  have hhi := ht.tsum_le_tsum hle hg.summable
  rw [hg.tsum_eq] at hhi
  have hs := ((summable_nat_add_iff (N + 1)).1 ht).sum_add_tsum_nat_add (N + 1)
  change (∑' n, f n) - (∑ n ∈ range (N + 1), f n) ∈ _
  rw [← hs, add_sub_cancel_left]
  exact ⟨hpos, hhi⟩

/-- Numerator of the dyadic partial sum over the primes below the given cutoff. -/
def prefixNumerator : ℕ → ℕ
  | 0 => 0
  | n + 1 => if n.Prime then 2 * prefixNumerator n + n else prefixNumerator n

/-- The integer recurrence computes the exact partial prime series below a strict cutoff. -/
theorem sum_range_nth_prime_div_pow (m : ℕ) :
    (∑ n ∈ range (Nat.count Nat.Prime m), (Nat.nth Nat.Prime n : ℝ) / 2 ^ (n + 1)) =
      (prefixNumerator m : ℝ) / 2 ^ Nat.count Nat.Prime m := by
  induction m with
  | zero => simp [prefixNumerator]
  | succ m ih =>
    by_cases h : m.Prime
    · simp only [Nat.count_succ, h, ite_true, sum_range_succ, Nat.nth_count h, ih, prefixNumerator]
      push_cast
      rw [pow_succ]
      field_simp
    · simpa [Nat.count_succ, h, prefixNumerator] using ih

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- The first 101 primes give the following exact numerator. -/
private theorem prefix_548 : Nat.count Nat.Prime 548 = 101 ∧
    prefixNumerator 548 = 9316329258278604653134747666625 := by decide +kernel

set_option maxRecDepth 8192 in
/-- The actual prime series belongs to this rational interval from the first 101 primes. -/
theorem primeSeries_mem_Ioc :
    primeSeries ∈ Set.Ioc (9316329258278604653134747666625 / 2 ^ 101 : ℝ)
      (9316329258278604653134747843057 / 2 ^ 101) := by
  obtain ⟨hc, ha⟩ := prefix_548
  have hp := sum_range_nth_prime_div_pow 548
  rw [hc, ha] at hp
  obtain ⟨hl, hu⟩ := primeSeries_sub_prefix 100
  rw [show 100 + 1 = 101 by decide, hp] at hl hu
  constructor <;> norm_num at hl hu ⊢ <;> linarith

set_option maxRecDepth 8192 in
/-- The value four in the residue-preserving construction lies strictly above the prime sum. -/
theorem primeSeries_mem_Ioo_three_four : primeSeries ∈ Set.Ioo (3 : ℝ) 4 := by
  obtain ⟨hl, hu⟩ := primeSeries_mem_Ioc
  constructor <;> norm_num at hl hu ⊢ <;> linarith

private theorem terminal_interval_check (i : Fin 71) :
    let c := 2 ^ 71 - 2 ^ (i : ℕ)
    let b := c * 9316329258278604653134747666625 / 2 ^ 101
    b * 2 ^ 101 ≤ c * 9316329258278604653134747666625 ∧
      c * 9316329258278604653134747843057 < (b + 1) * 2 ^ 101 := by
  revert i
  decide +kernel

set_option maxRecDepth 8192 in
/-- The first 72 gap tails of the actual prime series have pairwise distinct fractional parts. -/
theorem fract_gapTail_ne_of_le_seventy_one :
    ∀ i j, i < j → j ≤ 71 →
      Int.fract (ErdosTailOrbit.gapTail i) ≠ Int.fract (ErdosTailOrbit.gapTail j) := by
  apply (ErdosTailOrbit.fract_gapTail_terminal_iff 71).mp
  intro i hi he
  rw [ErdosTailOrbit.fract_gapTail, ErdosTailOrbit.fract_gapTail,
    ErdosTailOrbit.fract_primeTail, ErdosTailOrbit.fract_primeTail] at he
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp he.symm
  let c := 2 ^ 71 - 2 ^ i
  let b := c * 9316329258278604653134747666625 / 2 ^ 101
  have hp : 2 ^ i < 2 ^ 71 := Nat.pow_lt_pow_right (by decide : 1 < 2) hi
  have hc : 0 < (c : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hp
  have heq : (c : ℝ) * primeSeries = z := by
    change ((2 ^ 71 - 2 ^ i : ℕ) : ℝ) * primeSeries = z
    rw [Nat.cast_sub hp.le]
    push_cast
    linarith only [hz]
  obtain ⟨h₁, h₂⟩ := terminal_interval_check ⟨i, hi⟩
  have hb₁ : (b : ℝ) * 2 ^ 101 ≤ c * 9316329258278604653134747666625 := by exact_mod_cast h₁
  have hb₂ : (c : ℝ) * 9316329258278604653134747843057 < (b + 1) * 2 ^ 101 := by exact_mod_cast h₂
  obtain ⟨hlo, hhi⟩ := primeSeries_mem_Ioc
  have hl := mul_lt_mul_of_pos_left hlo hc
  have hu := mul_le_mul_of_nonneg_left hhi hc.le
  rw [heq] at hl hu
  have hz₁ : (b : ℝ) < z := by linarith only [hl, hb₁]
  have hz₂ : (z : ℝ) < b + 1 := by linarith only [hu, hb₂]
  have : (b : ℤ) < z := by exact_mod_cast hz₁
  have : z < (b : ℤ) + 1 := by exact_mod_cast hz₂
  omega

set_option maxRecDepth 8192 in
/-- The first 30 binary digits used by the explicit sum-four construction. -/
theorem floor_residue_correction_prefix :
    ⌊2 ^ 30 * ((4 - primeSeries) / 4)⌋ = (0b000101001101001010100010000111 : ℤ) := by
  obtain ⟨hl, hu⟩ := primeSeries_mem_Ioc
  rw [Int.floor_eq_iff]
  constructor <;> norm_num at hl hu ⊢ <;> linarith

/-- The Farey neighbors of the enclosure bound all positive denominators. -/
private theorem denominator_of_mem_interval {p q : ℤ} (hq : 0 < q)
    (hlo : 9316329258278604653134747666625 * q < 2535301200456458802993406410752 * p)
    (hhi : 2535301200456458802993406410752 * p ≤ 9316329258278604653134747843057 * q) :
    4817608739903 ≤ q := by
  have hl : 0 < 211819382558 * p - 778360816001 * q := by omega
  have hr : 0 < 16924636070687 * q - 4605789357345 * p := by omega
  omega

/-- The mediant attaining the denominator bound lies strictly inside the enclosure. -/
example :
    9316329258278604653134747666625 * (4817608739903 : ℤ) <
      2535301200456458802993406410752 * 17702996886688 ∧
    2535301200456458802993406410752 * (17702996886688 : ℤ) <
      9316329258278604653134747843057 * 4817608739903 := by decide

set_option maxRecDepth 8192 in
/-- Every representation of the Erdős prime series as an integer ratio with a positive
denominator has denominator at least 4,817,608,739,903. -/
theorem primeSeries_denominator_ge {p q : ℤ} (hq : 0 < q) (h : primeSeries = (p : ℝ) / q) :
    4817608739903 ≤ q := by
  obtain ⟨hl, hu⟩ := primeSeries_mem_Ioc
  rw [h] at hl hu
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  norm_num at hl hu
  apply denominator_of_mem_interval hq
  · exact_mod_cast (show (9316329258278604653134747666625 : ℝ) * q <
        2535301200456458802993406410752 * p by
      field_simp [hq'.ne'] at hl
      linarith)
  · exact_mod_cast (show (2535301200456458802993406410752 : ℝ) * p ≤
        9316329258278604653134747843057 * q by
      field_simp [hq'.ne'] at hu
      linarith)

/-- A strictly increasing sequence starts at two, has exactly the original modulo-four
digits of ρ, and sums to four with the prime-series weights. Each gap changes by zero or four. -/
theorem exists_same_digits_hasSum_four :
    ∃ x : ℕ → ℕ, StrictMono x ∧ x 0 = 2 ∧ (∀ n, x n ≡ Nat.nth Nat.Prime n [MOD 4]) ∧
      (∑' n : ℕ, (if x (n + 1) % 4 = 3 then (1 : ℝ) else 0) / 2 ^ (n + 1)) =
        Real.rokickiConstant ∧
      HasSum (fun n ↦ (x n : ℝ) / 2 ^ (n + 1)) 4 ∧
      ∀ n, x (n + 1) - x n = Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n ∨
        x (n + 1) - x n = Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n + 4 := by
  obtain ⟨x, hx, hprefix, hmod, hsum, hgap⟩ :=
    ErdosResidueCountermodel.exists_hasSum_four primeSeries_mem_Ioo_three_four.2.le
  refine ⟨x, hx, (hprefix 0 (by decide)).trans Nat.nth_prime_zero_eq_two, hmod, ?_, hsum, hgap⟩
  apply tsum_congr
  intro n
  have h : x (n + 1) % 4 = Nat.nth Nat.Prime (n + 1) % 4 := hmod (n + 1)
  rw [h, Real.rokickiDigit]
  split_ifs <;> simp

end RokickiConstant.ErdosPrimeSeries

#print axioms RokickiConstant.ErdosPrimeSeries.primeSeries_mem_Ioc
#print axioms RokickiConstant.ErdosPrimeSeries.primeSeries_mem_Ioo_three_four
#print axioms RokickiConstant.ErdosPrimeSeries.primeSeries_denominator_ge
#print axioms RokickiConstant.ErdosPrimeSeries.fract_gapTail_ne_of_le_seventy_one

#print axioms RokickiConstant.ErdosPrimeSeries.floor_residue_correction_prefix

#print axioms RokickiConstant.ErdosPrimeSeries.exists_same_digits_hasSum_four
