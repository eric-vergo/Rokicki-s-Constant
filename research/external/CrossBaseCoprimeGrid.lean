/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBasePrimeWord
import research.external.CrossBaseRelations
import RokickiConstant.General.GeneratingSeries

/-! # Restricted rational offsets for the first odd-denominator slope -/

namespace RokickiConstant.External

/-- The two signed combinations exclude rational offsets on the specified grid for
the odd-prime digit series. -/
theorem crossBase_coprimeGridObstruction {k L q t Q : ℕ} (hk : 2 ≤ k)
    (hL : 0 < L) (hq : 0 < q) (hQ : 0 < Q) (hc : q.Coprime (2 ^ L - 1))
    (hdiv : Q ∣ 2 ^ (k * L) - 1) (A : ℤ) :
    (q : ℝ) * Real.rokickiConstant + (digitSeries (((2 : ℂ) ^ k)⁻¹)).re ≠
        A / (2 ^ t * Q) ∧
    (q : ℝ) * Real.rokickiConstant - (digitSeries (((2 : ℂ) ^ k)⁻¹)).re ≠
        A / (2 ^ t * Q) := by
  let r : ℚ := A / (2 ^ t * Q)
  have hr : (r : ℝ) = A / (2 ^ t * Q) := by simp [r]
  obtain ⟨B, hB⟩ := hdiv
  have hpos : 1 ≤ 2 ^ (k * L) := Nat.one_le_two_pow
  have hB' : (2 : ℝ) ^ (k * L) - 1 = Q * B := by exact_mod_cast hB
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hg : ∃ z : ℤ, (2 : ℝ) ^ t * (2 ^ (k * L) - 1) * r = z := by
    refine ⟨A * B, ?_⟩
    rw [hr, hB']
    push_cast
    field_simp
  have h := CrossBase.CoprimeGrid.coprimeGridObstruction_proof Real.rokickiDigit k L q t r
    hk hL hq hc Real.rokickiDigit_le_one
    ((consecutivePrimesRuns_four (.inl rfl)).exists_forall_lt_rokickiDigit_eq
      fun _ ↦ Real.rokickiDigit_eq_zero_iff)
    ((consecutivePrimesRuns_four (.inr rfl)).exists_forall_lt_rokickiDigit_eq
      fun _ ↦ Real.rokickiDigit_eq_one_iff) hg
  have he := digitSeries_inv_natCast (2 ^ k)
  push_cast at he
  rw [he, Complex.ofReal_re]
  simpa only [hr, binaryTail_zero, expansionTail_zero, Real.rokickiConstant,
    Real.rokickiConstantBase]
    using h

/-- At base four with binary coefficient three, all intercepts whose odd denominator
divides `4 ^ L - 1` for some odd `L` are excluded. -/
theorem three_mul_add_sub_digitSeries_fourth_ne {L Q : ℕ} (hL : Odd L) (hQ : 0 < Q)
    (hd : Q ∣ 4 ^ L - 1) (t : ℕ) (A : ℤ) :
    3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re ≠ A / (2 ^ t * Q) ∧
    3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re ≠ A / (2 ^ t * Q) := by
  obtain ⟨j, hj⟩ := hL
  have hcop : Nat.Coprime 3 (2 ^ L - 1) := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    have hp : 2 ^ L ≡ 2 [MOD 3] := by
      rw [hj, pow_succ, pow_mul]
      simpa using ((show 2 ^ 2 ≡ 1 [MOD 3] by decide).pow j).mul_right 2
    have hpos : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    intro hh
    have hh' := (Nat.modEq_iff_dvd' hpos).mpr hh
    have : (1 : ℕ) ≡ 2 [MOD 3] := hh'.trans hp
    exact (by decide : ¬ (1 : ℕ) ≡ 2 [MOD 3]) this
  have h := crossBase_coprimeGridObstruction (k := 2) (q := 3) (t := t) (by decide)
    (by omega : 0 < L) (by decide) hQ hcop (by simpa [pow_mul] using hd) A
  simpa only [show (2 : ℂ) ^ 2 = 4 by norm_num, Nat.cast_ofNat] using h

/-- Both combinations exclude every intercept with denominator `9 * 2 ^ t`. -/
theorem three_mul_add_sub_digitSeries_fourth_ne_ninths (t : ℕ) (A : ℤ) :
    3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re ≠ A / (2 ^ t * 9) ∧
    3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re ≠ A / (2 ^ t * 9) := by
  simpa only [Nat.cast_ofNat] using three_mul_add_sub_digitSeries_fourth_ne
    (L := 3) (Q := 9) (by decide) (by decide) (by decide) t A

/-- Denominator five is excluded by the sparse-coefficient orbit obstruction, with
an arbitrary power of two in the denominator. -/
theorem three_mul_add_sub_digitSeries_fourth_ne_fifths (t : ℕ) (A : ℤ) :
    3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re ≠ A / (2 ^ t * 5) ∧
    3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re ≠ A / (2 ^ t * 5) := by
  rw [← show ((4 : ℕ) : ℂ) = 4 by norm_num, digitSeries_inv_natCast, Complex.ofReal_re]
  have hpos : 0 < (15 : ℤ) * 2 ^ t := by positivity
  constructor
  · intro h
    apply not_crossBase_relation_four_five t A (-(15 * 2 ^ t)) (by omega)
    unfold CrossBase.relation
    norm_num
    field_simp at h
    linear_combination -h
  · intro h
    apply not_crossBase_relation_four_five t (-A) (15 * 2 ^ t) (by omega)
    unfold CrossBase.relation
    norm_num
    field_simp at h
    linear_combination h

/-- The two surviving numerator classes at denominator fifteen differ by sign
between the sum and the difference. -/
theorem three_mul_add_sub_digitSeries_fourth_fifteenths_numerator (t : ℕ) (A : ℤ) :
    (3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * 15) →
      (15 : ℤ) ∣ A - 2 ^ t ∨ (15 : ℤ) ∣ A - 4 * 2 ^ t) ∧
    (3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * 15) →
      (15 : ℤ) ∣ A + 2 ^ t ∨ (15 : ℤ) ∣ A + 4 * 2 ^ t) := by
  rw [← show ((4 : ℕ) : ℂ) = 4 by norm_num, digitSeries_inv_natCast, Complex.ofReal_re]
  have lift (s : ℤ) (hs : s = 1 ∨ s = -1)
      (h : 3 * Real.rokickiConstant = A / (2 ^ t * 15) + s * Real.rokickiConstantBase 4) :=
    CrossBase.fifteenths_numerator Real.rokickiDigit_le_one
      ((consecutivePrimesRuns_four (.inl rfl)).exists_forall_lt_rokickiDigit_eq
        fun _ ↦ Real.rokickiDigit_eq_zero_iff)
      ((consecutivePrimesRuns_four (.inr rfl)).exists_forall_lt_rokickiDigit_eq
        fun _ ↦ Real.rokickiDigit_eq_one_iff)
      (q := 3) (t := t) (by decide) hs (by
        simpa only [Nat.cast_ofNat, binaryTail_zero, expansionTail_zero, Real.rokickiConstant,
          Real.rokickiConstantBase] using h)
  constructor
  · intro h
    have hh := lift (-1) (.inr rfl) (by push_cast; linarith)
    simpa [sub_eq_add_neg, mul_comm] using hh
  · intro h
    have hh := lift 1 (.inl rfl) (by push_cast; linarith)
    simpa [mul_comm] using hh

private theorem three_mul_add_sub_digitSeries_fourth_ne_of_test {t : ℕ} (A : ℤ)
    (htest : ∀ s : ℤ, s = 1 ∨ s = -1 →
      3 * binaryTail Real.rokickiDigit 0 = A / (2 ^ t * 15) + s * expansionTail 4 Real.rokickiDigit 0 →
      ((15 : ℤ) ∣ A + s * 2 ^ t ∨ (15 : ℤ) ∣ A + s * 2 ^ t * 4) → False) :
    3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re ≠ A / (2 ^ t * 15) ∧
    3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re ≠ A / (2 ^ t * 15) := by
  rw [← show ((4 : ℕ) : ℂ) = 4 by norm_num, digitSeries_inv_natCast, Complex.ofReal_re]
  have exclude (s : ℤ) (hs : s = 1 ∨ s = -1)
      (h : 3 * Real.rokickiConstant = A / (2 ^ t * 15) + s * Real.rokickiConstantBase 4) :
      False := by
    have h' : 3 * binaryTail Real.rokickiDigit 0 =
        A / (2 ^ t * 15) + s * expansionTail 4 Real.rokickiDigit 0 := by
      simpa only [binaryTail_zero, expansionTail_zero, Real.rokickiConstant,
        Real.rokickiConstantBase] using h
    have hc := CrossBase.fifteenths_numerator Real.rokickiDigit_le_one
      ((consecutivePrimesRuns_four (.inl rfl)).exists_forall_lt_rokickiDigit_eq
        fun _ ↦ Real.rokickiDigit_eq_zero_iff)
      ((consecutivePrimesRuns_four (.inr rfl)).exists_forall_lt_rokickiDigit_eq
        fun _ ↦ Real.rokickiDigit_eq_one_iff)
      (q := 3) (t := t) (by decide) hs (by simpa using h')
    exact htest s hs h' hc
  constructor
  · intro hh
    exact exclude (-1) (.inr rfl) (by push_cast; linarith)
  · intro hh
    exact exclude 1 (.inl rfl) (by push_cast; linarith)

/-- An occurrence of 0010010 at any odd-prime digit index excludes both signs
at every fifteenths denominator with dyadic exponent at most that index. -/
theorem three_mul_add_sub_digitSeries_fourth_ne_of_word {j t : ℕ}
    (hj : CrossBase.has0010010 Real.rokickiDigit j) (ht : t ≤ j) (A : ℤ) :
    3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re ≠ A / (2 ^ t * 15) ∧
    3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re ≠ A / (2 ^ t * 15) :=
  three_mul_add_sub_digitSeries_fourth_ne_of_test A fun _ hs hr hc ↦
    (Nat.not_lt_of_ge ht) (CrossBase.lt_of_fifteenths_double_word
      Real.rokickiDigit_le_one hs hr hc hj)

/-- A genuine run of three at an odd prime-digit index excludes all fifteenths
offsets whose dyadic factor clears by the preceding index. -/
theorem three_mul_add_sub_digitSeries_fourth_ne_of_odd_run_three {n t : ℕ} (ht : t ≤ 2 * n)
    (h₁ : Real.rokickiDigit (2 * n) ≠ Real.rokickiDigit (2 * n + 1))
    (h₂ : Real.rokickiDigit (2 * n + 2) = Real.rokickiDigit (2 * n + 1))
    (h₃ : Real.rokickiDigit (2 * n + 3) = Real.rokickiDigit (2 * n + 1)) (A : ℤ) :
    3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re ≠ A / (2 ^ t * 15) ∧
    3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re ≠ A / (2 ^ t * 15) :=
  three_mul_add_sub_digitSeries_fourth_ne_of_test A fun _ hs hr hc ↦
    (Nat.not_lt_of_ge ht) (CrossBase.lt_of_fifteenths_run_three
      Real.rokickiDigit_le_one hs hr hc h₁ h₂ h₃)

/-- The explicitly verified prime block excludes the entire grid through exponent 134. -/
theorem three_mul_add_sub_digitSeries_fourth_ne_small_fifteenths {t : ℕ} (ht : t ≤ 134) (A : ℤ) :
    3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re ≠ A / (2 ^ t * 15) ∧
    3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re ≠ A / (2 ^ t * 15) :=
  three_mul_add_sub_digitSeries_fourth_ne_of_word CrossBase.rokickiDigit_has0010010 ht A

end RokickiConstant.External

#print axioms RokickiConstant.External.crossBase_coprimeGridObstruction
#print axioms RokickiConstant.External.three_mul_add_sub_digitSeries_fourth_ne
#print axioms RokickiConstant.External.three_mul_add_sub_digitSeries_fourth_ne_ninths

#print axioms RokickiConstant.External.three_mul_add_sub_digitSeries_fourth_ne_fifths

#print axioms RokickiConstant.External.three_mul_add_sub_digitSeries_fourth_fifteenths_numerator

#print axioms RokickiConstant.External.three_mul_add_sub_digitSeries_fourth_ne_small_fifteenths

#print axioms RokickiConstant.External.three_mul_add_sub_digitSeries_fourth_ne_of_odd_run_three
