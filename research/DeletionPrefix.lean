/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionWitnessTargets
import research.PolynomialHeightPrimeInput

/-! # Reading prime subwords from the verified 12,288-bit integer -/

open Real Finset
namespace RokickiConstant.SparseDeletion

/-- Integer represented by a prefix of a binary sequence. -/
def word (d : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, d i * 2^(n-1-i)

theorem word_succ (d : ℕ → ℕ) (n : ℕ) :
    word d (n+1) = 2 * word d n + d n := sum_range_succ_mul_two_pow n

theorem word_div {d : ℕ → ℕ} (hd : ∀ i, d i ≤ 1) {n N : ℕ} (h : n ≤ N) :
    word d N / 2^(N-n) = word d n := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N h ih =>
    rw [Nat.succ_sub h, pow_succ', ← Nat.div_div_eq_div_mul, word_succ]
    have : (2 * word d N + d N) / 2 = word d N := by have := hd N; omega
    rw [this, ih]

theorem word_encloses {d : ℕ → ℕ} (hd : ∀ i, d i ≤ 1) (n : ℕ) :
    (word d n : ℝ) / 2^n ≤ binaryTail d 0 ∧
      binaryTail d 0 ≤ ((word d n + 1 : ℕ) : ℝ) / 2^n := by
  have he := two_pow_mul_tsum_eq hd n
  rw [← binaryTail_zero] at he
  have ht := binaryTail_mem_Icc hd n
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity), mul_comm (binaryTail d 0),
    he, Nat.cast_add, Nat.cast_one]
  unfold word
  exact ⟨le_add_of_nonneg_right ht.1, add_le_add_right ht.2 _⟩

theorem prime_word_eq {n A : ℕ}
    (h : (A : ℝ) / 2^n ≤ rokickiConstant ∧
      rokickiConstant ≤ ((A+1 : ℕ) : ℝ) / 2^n) : word rokickiDigit n = A := by
  change oeisA362583 n = A
  have h₀ := rokickiConstant_sub_oeisA362583_div_mem_Ioo n
  have hp : (0 : ℝ) < 2^n := by positivity
  have hl : (A : ℝ) / 2^n < ((oeisA362583 n : ℝ) + 1) / 2^n := by
    rw [add_div]
    linarith [h.1, h₀.2]
  have hu : (oeisA362583 n : ℝ) / 2^n < ((A+1 : ℕ) : ℝ) / 2^n :=
    (sub_pos.mp h₀.1).trans_le h.2
  rw [div_lt_div_iff_of_pos_right hp] at hl hu
  have h' : A < oeisA362583 n + 1 := by exact_mod_cast hl
  have h'' : oeisA362583 n < A + 1 := by exact_mod_cast hu
  omega

/-- Extract a prefix by integer division, without re-running a prime sieve. -/
def inputWord (n : ℕ) := Height.primePrefix12288 / 2^(12288-n)

theorem inputWord_eq {n : ℕ} (h : n ≤ 12288) :
    word rokickiDigit n = inputWord n := by
  rw [← word_div rokickiDigit_le_one h, prime_word_eq Height.primePrefix12288_encloses]
  rfl

theorem inputBit {n : ℕ} (h : n < 12288) :
    rokickiDigit n = inputWord (n+1) % 2 := by
  rw [← inputWord_eq h, word_succ]
  have := rokickiDigit_le_one n
  omega

end RokickiConstant.SparseDeletion
