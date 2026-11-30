/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CharacterTraceTargets
import research.CharacterCyclotomicRestriction

/-! # Complex conjugation of prime readings and their coefficient fields -/

open ComplexConjugate

namespace RokickiConstant

/-- The inverse-power reading is the complex conjugate of the original reading.
The denominator has real coefficients, so it is fixed under conjugation. -/
theorem complexCharacterReading_pow_sub_eq_conj {q h : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hh : 0 < h) (hχ : orderOf χ = h)
    {j : ℕ} (hj : j ≤ h) (b : ℕ) :
    complexCharacterReading (χ ^ (h-j)) b = conj (complexCharacterReading (χ ^ j) b) := by
  simp only [complexCharacterReading, Complex.conj_tsum]
  apply tsum_congr
  intro n
  simp only [map_div₀, map_pow, map_natCast, MulChar.pow_apply_coe]
  congr 1
  have hroot (u : (ZMod q)ˣ) : χ u ^ h = 1 := by
    rw [← MulChar.pow_apply_coe, ← hχ, pow_orderOf_eq_one, MulChar.one_apply_coe]
  let z := χ (coprimePrimeUnit q n)
  have hz : z ^ h = 1 := hroot _
  have hn : z ≠ 0 := fun he ↦ by simp [he,hh.ne'] at hz
  change z ^ (h-j) = conj z ^ j
  rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hz hh.ne'), inv_pow]
  apply (mul_left_inj' (pow_ne_zero j hn)).mp
  rw [← pow_add, Nat.sub_add_cancel hj, hz, inv_mul_cancel₀ (pow_ne_zero j hn)]

/-- Complex conjugation preserves the embedded cyclotomic coefficient field. -/
theorem conj_mem_complexCharacterField {h : ℕ} (hh : 0 < h) {z : ℂ}
    (hz : z ∈ complexCharacterField h) : conj z ∈ complexCharacterField h := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (h:ℂ))
  change z ∈ IntermediateField.adjoin ℚ {ζ} at hz
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = ζ := Set.mem_singleton_iff.mp hx
    have hp : IsPrimitiveRoot ζ h := Complex.isPrimitiveRoot_exp h hh.ne'
    rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hp.pow_eq_one hh.ne')]
    exact inv_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ζ))
  | algebraMap r =>
    rw [show algebraMap ℚ ℂ r = (r:ℂ) from rfl, map_ratCast]
    exact (complexCharacterField h).algebraMap_mem r
  | add x y _ _ tx ty =>
    rw [map_add]
    exact add_mem tx ty
  | inv x _ tx =>
    rw [map_inv₀]
    exact inv_mem tx
  | mul x y _ _ tx ty =>
    rw [map_mul]
    exact mul_mem tx ty

/-- Membership in the embedded coefficient field is equivalent to lying in
the range of its inclusion into the complex numbers. -/
theorem mem_complexCharacterField_iff_mem_range (h : ℕ) (z : ℂ) :
    z ∈ complexCharacterField h ↔ z ∈ Set.range (complexCharacterField h).val := by
  constructor
  · exact fun hz ↦ ⟨⟨z,hz⟩,rfl⟩
  · rintro ⟨a,rfl⟩
    exact a.property

/-- For exact order five, escape by some unit power forces one of the first
two readings to escape its embedded coefficient field. -/
theorem complexCharacterReading_one_or_two_not_mem_of_order_five {q b : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : orderOf χ = 5)
    (hescape : ∃ t : (ZMod 5)ˣ,
      complexCharacterReading (χ ^ (t : ZMod 5).val) b ∉ complexCharacterField 5) :
    complexCharacterReading χ b ∉ complexCharacterField 5 ∨
      complexCharacterReading (χ ^ 2) b ∉ complexCharacterField 5 := by
  let : Fact (1 < (5:ℕ)) := ⟨by decide⟩
  by_contra! h
  obtain ⟨t,ht⟩ := hescape
  let j := (t : ZMod 5).val
  have hlt : j < 5 := ZMod.val_lt _
  have hj : j ≠ 0 := fun he ↦ t.ne_zero ((ZMod.val_eq_zero _).mp he)
  have h1 : complexCharacterReading (χ ^ 1) b ∈ complexCharacterField 5 := by simpa using h.1
  have h2 := h.2
  have h3 : complexCharacterReading (χ ^ 3) b ∈ complexCharacterField 5 := by
    rw [show (3:ℕ) = 5-2 by decide,
      complexCharacterReading_pow_sub_eq_conj χ (by decide) hχ (by decide)]
    exact conj_mem_complexCharacterField (by decide) h2
  have h4 : complexCharacterReading (χ ^ 4) b ∈ complexCharacterField 5 := by
    rw [show (4:ℕ) = 5-1 by decide,
      complexCharacterReading_pow_sub_eq_conj χ (by decide) hχ (by decide)]
    exact conj_mem_complexCharacterField (by decide) h1
  apply ht
  change complexCharacterReading (χ ^ j) b ∈ complexCharacterField 5
  obtain he | he | he | he : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  · exact he.symm ▸ h1
  · exact he.symm ▸ h2
  · exact he.symm ▸ h3
  · exact he.symm ▸ h4

end RokickiConstant

#print axioms RokickiConstant.complexCharacterReading_pow_sub_eq_conj
#print axioms RokickiConstant.conj_mem_complexCharacterField
#print axioms RokickiConstant.complexCharacterReading_one_or_two_not_mem_of_order_five
