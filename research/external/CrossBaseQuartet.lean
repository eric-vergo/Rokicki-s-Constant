/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseQuartetGrid
import research.external.CrossBaseRelations
import RokickiConstant.General.GeneratingSeries

/-! # Two negating rotations for the prime digit stream -/

namespace RokickiConstant.External

private theorem factor_coprime (N : ℕ) : Nat.Coprime (4 ^ N + 1) 3 := by
  apply Nat.Coprime.symm
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  have h : 4 ^ N ≡ 1 [MOD 3] := by simpa using (show 4 ≡ 1 [MOD 3] by decide).pow N
  change 4 ^ N % 3 = 1 % 3 at h
  omega

private theorem fifths_impossible (t : ℕ) (A : ℤ) :
    ¬ (3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * 5) ∨
       3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * 5)) := by
  rw [← show ((4 : ℕ) : ℂ) = 4 by norm_num, digitSeries_inv_natCast, Complex.ofReal_re]
  have hpos : 0 < (15 : ℤ) * 2 ^ t := by positivity
  rintro (h | h)
  · apply not_crossBase_relation_four_five t A (-(15 * 2 ^ t)) (by omega)
    unfold CrossBase.relation
    norm_num
    field_simp at h
    linear_combination -h
  · apply not_crossBase_relation_four_five t (-A) (15 * 2 ^ t) (by omega)
    unfold CrossBase.relation
    norm_num
    field_simp at h
    linear_combination h

/-- Every numerator is excluded when the odd denominator divides a product
of two negating factors at distinct scales. -/
theorem three_mul_add_sub_digitSeries_fourth_ne_quartet {N M Q : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hMN : 2 * M ∣ N) (hQ : 0 < Q)
    (hd : Q ∣ (4 ^ N + 1) * (4 ^ M + 1)) (t : ℕ) (A : ℤ) :
    3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re ≠ A / (2 ^ t * Q) ∧
    3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re ≠ A / (2 ^ t * Q) := by
  have hcop : IsCoprime (Q : ℤ) 3 := by
    have h := Nat.Coprime.of_dvd_left hd ((factor_coprime N).mul_left (factor_coprime M))
    exact_mod_cast h.isCoprime
  rw [← not_or]
  intro he
  have he' := he
  let r : ℚ := A / (2 ^ t * Q)
  have hr : (r : ℝ) = A / (2 ^ t * Q) := by simp [r]
  obtain ⟨B, hB⟩ := hd
  have hB' : ((4 : ℝ) ^ N + 1) * (4 ^ M + 1) = Q * B := by exact_mod_cast hB
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hg : ∃ z : ℤ, (2 : ℝ) ^ t * ((4 ^ N + 1) * (4 ^ M + 1)) * r = z := by
    refine ⟨A * B, ?_⟩
    rw [hr, hB']
    push_cast
    field_simp
  rw [← show ((4 : ℕ) : ℂ) = 4 by norm_num, digitSeries_inv_natCast, Complex.ofReal_re] at he
  obtain ⟨z, hz⟩ := CrossBase.CoprimeGrid.quartetRestriction_proof
    Real.rokickiDigit N M t r hN hM hMN Real.rokickiDigit_le_one
    ((consecutivePrimesRuns_four (.inl rfl)).exists_forall_lt_rokickiDigit_eq
      fun _ ↦ Real.rokickiDigit_eq_zero_iff)
    ((consecutivePrimesRuns_four (.inr rfl)).exists_forall_lt_rokickiDigit_eq
      fun _ ↦ Real.rokickiDigit_eq_one_iff) hg (by
        simpa only [hr, binaryTail_zero, expansionTail_zero, Real.rokickiConstant,
          Real.rokickiConstantBase] using he)
  rw [hr] at hz
  field_simp at hz
  have hdvd : (Q : ℤ) ∣ 3 * (5 * A) :=
    ⟨z, by exact_mod_cast (show (3 : ℝ) * (5 * A) = Q * z by linarith)⟩
  obtain ⟨b, hb⟩ := hcop.dvd_of_dvd_mul_left hdvd
  have hclear : (A : ℝ) / (2 ^ t * Q) = b / (2 ^ t * 5) := by
    have h : (5 : ℝ) * A = Q * b := by exact_mod_cast hb
    field_simp
    linarith
  rw [hclear] at he'
  exact fifths_impossible t b he'

/-- The two factors 65537 and 5 have different orders of four. -/
theorem three_mul_add_sub_digitSeries_fourth_ne_denominator_327685 (t : ℕ) (A : ℤ) :
    3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re ≠ A / (2 ^ t * 327685) ∧
    3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re ≠ A / (2 ^ t * 327685) := by
  simpa using three_mul_add_sub_digitSeries_fourth_ne_quartet
    (N := 8) (M := 1) (Q := 327685) (by decide) (by decide) (by decide) (by decide) (by decide) t A

end RokickiConstant.External

#print axioms RokickiConstant.External.three_mul_add_sub_digitSeries_fourth_ne_quartet
#print axioms RokickiConstant.External.three_mul_add_sub_digitSeries_fourth_ne_denominator_327685
