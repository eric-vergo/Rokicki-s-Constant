/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseFareyTest
import research.CrossBaseRelations
import research.PolynomialHeightPrimeInput

/-! # Simultaneous binary and sparse enclosures from one certified prefix -/

open Real

namespace RokickiConstant.CrossBase.Farey

/-- Read the low n bits of p in base four. -/
def sparse : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, p => 4 * sparse n (p / 2) + p % 2

private theorem prefix_succ (n : ℕ) :
    oeisA362583 (n + 1) = 2 * oeisA362583 n + rokickiDigit n :=
  sum_range_succ_mul_two_pow n

private theorem prefix_div (n k : ℕ) : oeisA362583 (n + k) / 2 ^ k = oeisA362583 n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, prefix_succ, pow_succ', ← Nat.div_div_eq_div_mul]
    have := rokickiDigit_le_one (n + k)
    rw [show (2 * oeisA362583 (n + k) + rokickiDigit (n + k)) / 2 =
      oeisA362583 (n + k) by omega]
    exact ih

private theorem sparse_eq (n : ℕ) :
    4 ^ n * rokickiConstantBase 4 = sparse n (oeisA362583 n) + expansionTail 4 rokickiDigit n := by
  induction n with
  | zero =>
    rw [expansionTail_zero]
    simp [sparse, rokickiConstantBase]
  | succ n ih =>
    have := rokickiDigit_le_one n
    rw [sparse, prefix_succ, show (2 * oeisA362583 n + rokickiDigit n) / 2 =
        oeisA362583 n by omega, show (2 * oeisA362583 n + rokickiDigit n) % 2 =
        rokickiDigit n by omega, expansionTail_succ (by decide)
      (fun j ↦ (rokickiDigit_le_one j).trans_lt (by decide : 1 < 4)), pow_succ', mul_assoc, ih]
    push_cast
    ring

private theorem prefix_eq {p n : ℕ}
    (h : (p : ℝ) / 2 ^ n ≤ rokickiConstant ∧
      rokickiConstant ≤ ((p + 1 : ℕ) : ℝ) / 2 ^ n) : oeisA362583 n = p := by
  have h₀ := rokickiConstant_mem_Ioo n
  have hp : 0 < (2 : ℝ) ^ n := by positivity
  have hl := (div_lt_div_iff_of_pos_right hp).mp (lt_of_le_of_lt h.1 h₀.2)
  have hu := (div_lt_div_iff_of_pos_right hp).mp (lt_of_lt_of_le h₀.1 h.2)
  have h₁ : p < oeisA362583 n + 1 := by exact_mod_cast hl
  have h₂ : oeisA362583 n < p + 1 := by exact_mod_cast hu
  omega

/-- The integer numerator used in the enclosure. A true flag means addition. -/
def center (n p : ℕ) (plus : Bool) : ℕ :=
  let y := sparse n (p / 2 ^ n)
  if plus then 3 * p + y else 3 * p - y

private theorem enclose {p n : ℕ} (h : oeisA362583 (n + n) = p)
    (h₀ : sparse n (p / 2 ^ n) < 3 * p) (plus : Bool) :
    bounds (center n p plus) (2 ^ (n + n))
      (if plus then 3 * rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re
       else 3 * rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re) := by
  have h₁ : 1 ≤ 3 * center n p plus := by
    cases plus <;> simp only [center, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hb := rokickiConstant_mem_Ioo (n + n)
  rw [h] at hb
  have h₂ : 0 < (2 : ℝ) ^ (n + n) := by positivity
  have hl := (div_lt_iff₀ h₂).mp hb.1
  have hu := (lt_div_iff₀ h₂).mp hb.2
  have hy := sparse_eq n
  have hw := prefix_div n n
  rw [h] at hw
  rw [← hw, show (4 : ℝ) ^ n = 2 ^ (n + n) by rw [← two_mul, pow_mul]; norm_num] at hy
  have ht := expansionTail_rokickiDigit_mem_Icc (by decide : 2 ≤ 4) n
  norm_num at ht
  rw [← show ((4 : ℕ) : ℂ) = 4 by norm_num, digitSeries_inv_natCast,
    Complex.ofReal_re, bounds, Nat.cast_sub h₁]
  cases plus <;> simp only [center, Bool.false_eq_true, ↓reduceIte] <;>
    push_cast [Nat.cast_sub h₀.le] <;> constructor <;> linarith only [hl, hu, hy, ht.1, ht.2]

set_option exponentiation.threshold 12288 in
/-- Simultaneous enclosure from the original prime digits, with only
the usual bounds on unread tails. -/
theorem prime_bounds (plus : Bool) :
    bounds (center 6144 Height.primePrefix12288 plus) (2 ^ 12288)
      (if plus then 3 * rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re
       else 3 * rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re) := by
  refine enclose (n := 6144) (prefix_eq Height.primePrefix12288_encloses) ?_ plus
  set_option maxRecDepth 50000 in
    decide +kernel

end RokickiConstant.CrossBase.Farey

#print axioms RokickiConstant.CrossBase.Farey.prime_bounds
