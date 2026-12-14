/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ShellExcursionTargets

/-! # A balanced period controls every prefix, including a final partial copy -/

open Filter Real Finset
namespace RokickiConstant.Stammer

theorem excess_le_length (n k : ℕ) : |excess n k| ≤ k := by
  have hl : 0 ≤ ∑ i ∈ range k, (rokickiDigit (n + i) : ℝ) := by positivity
  have hu : (∑ i ∈ range k, (rokickiDigit (n + i) : ℝ)) ≤ k := by
    simpa using sum_le_card_nsmul (range k) (fun i ↦ (rokickiDigit (n + i) : ℝ)) 1
      (fun i _ ↦ by exact_mod_cast rokickiDigit_le_one (n + i))
  unfold excess
  rw [abs_le]
  constructor <;> linarith

theorem balanced_prefix {a : ℤ} {n q P k : ℕ}
    (hq : 1 < q) (hodd : q.Coprime 2) (ha : q.Coprime a.natAbs)
    (hclose : |rokickiConstant - (a : ℝ) / ((2 : ℝ) ^ n * q)| < 1 / ((2 : ℝ) ^ n * q) ^ 2)
    (hP : 0 < P) (hmod : 2 ^ P ≡ 1 [MOD q]) (hB : gridExcess a q P = 0)
    (hk : k ≤ Nat.log 2 (2 ^ n * q)) : |excess n k| ≤ P := by
  let r := k / P
  have he : r * P + k % P = k := Nat.div_add_mod' k P
  have hs : excess n (r * P) = 0 := by
    by_cases hr : r = 0
    · simp [hr, excess]
    have hu : P ≤ Nat.log 2 (2 ^ n * q) :=
      (Nat.le_mul_of_pos_left P (Nat.pos_of_ne_zero hr)).trans (by omega)
    have hmatch : excess n P = gridExcess a q P := by
      unfold excess gridExcess
      congr 2
      apply sum_congr rfl
      intro i hi
      rw [rootGridPrefixLaw_proof a n q hq hodd ha hclose i ((mem_range.mp hi).trans_le hu)]
    rw [excess_copies (rootGrid_prime_copies hq hodd ha hclose hP hmod (by omega)),
      hmatch, hB, mul_zero]
  rw [← he, excess_add, hs, zero_add]
  exact (excess_le_length _ _).trans (Nat.cast_le.mpr (Nat.mod_lt k hP).le)

end RokickiConstant.Stammer
