/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseLocalPrefixTargets
import research.CrossBaseLocalWord
import research.PolynomialHeightPrimeInput

/-! # The two impossible corrections in the certified prime prefix -/

namespace RokickiConstant.CrossBase.Sync

open Real

private theorem bit_of_prefix {p k i : ℕ} (hi : i < k)
    (h : (p : ℝ) / 2 ^ k ≤ rokickiConstant ∧
      rokickiConstant ≤ ((p + 1 : ℕ) : ℝ) / 2 ^ k) :
    rokickiDigit i = p / 2 ^ (k - (i + 1)) % 2 := by
  have h₀ := rokickiConstant_mem_Ioo k
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  have h₁ : p < oeisA362583 k + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hp).mp (lt_of_le_of_lt h.1 h₀.2)
  have h₂ : oeisA362583 k < p + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hp).mp (lt_of_lt_of_le h₀.1 h.2)
  rw [show p = oeisA362583 k by omega, ← nat_floor_two_pow_mul_rokickiConstant,
    ← Nat.floor_div_natCast, ← nat_floor_two_pow_succ_mul_rokickiConstant_mod_two]
  push_cast
  have hpow : (2 : ℝ) ^ k = 2 ^ (i + 1) * 2 ^ (k - (i + 1)) := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  rw [hpow, mul_right_comm, mul_div_cancel_right₀ _ (by positivity)]

/-- At the sum test the correction equals two. At the difference test
the four remaining output bits suffice for either unread next digit. -/
theorem impossible_corrections :
    correction rokickiDigit (-1) 6141 = 2 ∧ correction rokickiDigit 1 6142 < 0 := by
  have bits : rokickiDigit 6141 = 1 ∧ rokickiDigit 6142 = 0 ∧
      rokickiDigit 12282 = 0 ∧ rokickiDigit 12283 = 0 ∧ rokickiDigit 12284 = 0 ∧
      rokickiDigit 12285 = 1 ∧ rokickiDigit 12286 = 1 ∧ rokickiDigit 12287 = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [bit_of_prefix (by decide) Height.primePrefix12288_encloses] <;> decide +kernel
  obtain ⟨ha, hb, h₀, h₁, h₂, h₃, h₄, h₅⟩ := bits
  have h₆ := rokickiDigit_le_one 12288
  norm_num [correction, defect, state, tag, ha, hb, h₀, h₁, h₂, h₃, h₄, h₅]
  split <;> omega

/-- Only the two run hypotheses remain in the generic Lean 4.36 proof. -/
theorem localPrefixRestriction_of_runs
    (h₀ : ∀ K, ∃ n, ∀ j < K, rokickiDigit (n + j) = 0)
    (h₁ : ∀ K, ∃ n, ∀ j < K, rokickiDigit (n + j) = 1) :
    localPrefixRestriction := by
  intro Q t A ho
  rw [← show ((4 : ℕ) : ℂ) = 4 by norm_num, digitSeries_inv_natCast, Complex.ofReal_re]
  constructor
  · intro he
    by_contra! ht
    have hc := correction_grid (s := -1) (A := A) rokickiDigit_le_one (.inr rfl) ho h₀ h₁
      (t := t) (by simpa [binaryTail_zero, expansionTail_zero, rokickiConstant,
        rokickiConstantBase] using he) 6141 ht
    have := hc.2
    linarith [impossible_corrections.1]
  · intro he
    by_contra! ht
    have hc := correction_grid (s := 1) (A := A) rokickiDigit_le_one (.inl rfl) ho h₀ h₁
      (t := t) (by simpa [binaryTail_zero, expansionTail_zero, rokickiConstant,
        rokickiConstantBase] using he) 6142 ht
    exact (not_lt.mpr hc.1) impossible_corrections.2

end RokickiConstant.CrossBase.Sync

#print axioms RokickiConstant.CrossBase.Sync.impossible_corrections
#print axioms RokickiConstant.CrossBase.Sync.localPrefixRestriction_of_runs
