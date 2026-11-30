/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.Data.Nat.Prime.Factorial
import RokickiConstant.General.Decoding

/-! # A kernel-computable prime-prefix certificate -/

open Real Finset

namespace RokickiConstant.Height

/-- Within the certified range every composite has a prime factor at most 362. -/
def primeTest (n : ℕ) : Bool :=
  if n ≤ 362 then decide n.Prime else n.gcd (Nat.factorial 362) == 1

theorem primeTest_eq_true {n : ℕ} (hn : n ≤ 131543) : primeTest n = true ↔ n.Prime := by
  unfold primeTest
  split_ifs with hs
  · exact decide_eq_true_iff
  · rw [beq_iff_eq]
    change n.Coprime (Nat.factorial 362) ↔ n.Prime
    constructor
    · intro h
      by_contra hp
      have hfac := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp h
      have hl := Nat.minFac_sq_le_self (by omega : 0 < n) hp
      nlinarith [show 363 ≤ n.minFac by omega]
    · exact fun hp ↦ hp.coprime_factorial_of_lt (by omega)

/-- Scan a consecutive interval in increasing order, appending the bit at every odd prime. -/
def scanPrefix : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, state => state
  | len + 1, n, state =>
    scanPrefix len (n + 1) (if primeTest n then
      (state.1 + 1, 2 * state.2 + if n % 4 = 3 then 1 else 0) else state)

private theorem oeisA362583_succ (n : ℕ) :
    oeisA362583 (n+1) = 2 * oeisA362583 n + rokickiDigit n := by
  unfold oeisA362583
  rw [sum_range_succ, mul_sum]
  simp only [Nat.add_one_sub_one, Nat.sub_self, pow_zero, mul_one]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [show n-i = (n-1-i)+1 by have := mem_range.mp hi; omega, pow_succ]
  ring

/-- At a frontier n, the count and the binary integer are those of the original bits. -/
def ValidPrefix (n : ℕ) (state : ℕ × ℕ) : Prop :=
  Nat.count Nat.Prime n = state.1 + 1 ∧ oeisA362583 state.1 = state.2

theorem validPrefix_start : ValidPrefix 3 (0,0) := by
  constructor
  · decide +kernel
  · simp [oeisA362583]

theorem scanPrefix_valid (len n : ℕ) (s : ℕ × ℕ) (hn : n + len ≤ 131544)
    (h : ValidPrefix n s) : ValidPrefix (n + len) (scanPrefix len n s) := by
  induction len generalizing n s with
  | zero => simpa [scanPrefix] using h
  | succ len ih =>
    rw [show n+(len+1) = (n+1)+len by omega,scanPrefix]
    apply ih _ _ (by omega)
    obtain ⟨hc,hw⟩ := h
    rcases s with ⟨c,w⟩
    dsimp only [Prod.fst,Prod.snd] at hc hw
    split
    next ht =>
      have hp := (primeTest_eq_true (by omega)).mp ht
      constructor
      · simp [Nat.count_succ,hp,hc]
      · have he := Nat.nth_count hp
        rw [hc] at he
        simp [oeisA362583_succ,rokickiDigit,he,hw]
    next ht =>
      have hp : ¬ n.Prime := fun hp ↦ ht ((primeTest_eq_true (by omega)).mpr hp)
      exact ⟨by simpa [Nat.count_succ,hp] using hc,hw⟩

/-- A numeral obtained from a verified scan encloses the actual real series. -/
theorem prefix_encloses {n k a : ℕ} (h : ValidPrefix n (k,a)) :
    (a : ℝ) / 2^k ≤ rokickiConstant ∧ rokickiConstant ≤ (a+1 : ℕ) / (2:ℝ)^k := by
  have H := rokickiConstant_sub_oeisA362583_div_mem_Ioo k
  have hw : oeisA362583 k = a := h.2
  rw [hw] at H
  have hp : (0:ℝ) < 2^k := by positivity
  constructor
  · linarith [H.1]
  · push_cast
    rw [add_div]
    linarith [H.2]

/-- Extend a certified frontier by a block whose computed result has been kernel checked. -/
theorem validPrefix_step {n len c w c' w' : ℕ} (h : ValidPrefix n (c,w))
    (hn : n + len ≤ 131544) (hv : scanPrefix len n (c,w) = (c',w')) :
    ValidPrefix (n+len) (c',w') := hv ▸ scanPrefix_valid len n (c,w) hn h

end RokickiConstant.Height
