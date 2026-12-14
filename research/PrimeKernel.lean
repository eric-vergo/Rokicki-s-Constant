/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeKernelTargets
import Mathlib.Algebra.Field.ZMod

/-! # Diagonal and nonprincipal parts of the prime-modulus mixed product -/

open Finset DirichletCharacter
open scoped ComplexConjugate
namespace RokickiConstant.MarkedMoments

theorem primeMain_leading {H ℓ : ℕ} (hh : 2 ≤ H) (hl : H ≤ ℓ) :
    (H : ℝ) / (ℓ - 1 : ℝ) ≤ primeMain H ℓ := by
  have hs : ‖∑ j ∈ range H, Complex.I^j‖^2 ≤ 2 := by
    have he : ‖Complex.I - 1‖^2 = 2 := by
      norm_num [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hb := norm_sub_le (Complex.I^H) 1
    rw [← geom_sum_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, norm_one] at hb
    have ht := pow_le_pow_left₀ (by positivity) hb 2
    rw [mul_pow, he] at ht
    linarith
  have hH : (2 : ℝ) ≤ H := by exact_mod_cast hh
  have hℓ : (2 : ℝ) ≤ ℓ := by exact_mod_cast hh.trans hl
  have hpos : 0 < (ℓ : ℝ) - 1 := by linarith
  unfold primeMain
  field_simp
  linarith

variable {ℓ : ℕ} [Fact ℓ.Prime] [Fintype (ActiveCharacter ℓ)]

private theorem orthogonal_active {a b : ZMod ℓ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ χ : ActiveCharacter ℓ, χ.val b * conj (χ.val a) =
      (if b = a then (ℓ : ℂ) - 1 else 0) - 1 := by
  classical
  let f (χ : DirichletCharacter ℂ ℓ) := χ b * conj (χ a)
  have hs : ∑ χ, f χ = if a = b then (ℓ.totient : ℂ) else 0 := by
    rw [← sum_char_inv_mul_char_eq ℂ (isUnit_iff_ne_zero.mpr ha)]
    apply sum_congr rfl
    intro χ _
    have hc : conj (χ a) = χ a⁻¹ :=
      (MulChar.star_apply' χ a).trans (MulChar.inv_apply' χ a)
    exact (mul_comm _ _).trans (congrArg (· * χ b) hc)
  have he : f 1 = 1 := by
    simp [f, MulChar.one_apply (isUnit_iff_ne_zero.mpr ha),
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hb)]
  have hp : ℓ.Prime := Fact.out
  rw [← sum_subtype (univ.erase 1) (p := fun χ : DirichletCharacter ℂ ℓ ↦ χ ≠ 1)
    (fun χ ↦ by simp) f, sum_erase_eq_sub (mem_univ _), he, hs, Nat.totient_prime hp,
    Nat.cast_sub hp.one_le, Nat.cast_one]
  simp only [show a = b ↔ b = a from eq_comm]

private theorem shiftWeight_eq {p i j : ℕ} (hp : (p : ZMod ℓ) ≠ 0) (hi : i < ℓ) (hj : j < ℓ) :
    (shiftWeight ℓ p i j : ℂ) =
      ((if i = j then (ℓ : ℂ) else 0) - 1) / (ℓ - 1 : ℂ)^2 -
      (ℓ : ℂ) / (ℓ - 1 : ℂ)^2 *
        ∑ χ : ActiveCharacter ℓ, χ.val p * conj (χ.val ((i : ZMod ℓ) - j)) := by
  have hℓ : ℓ.Prime := Fact.out
  have hn : (ℓ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hℓ.ne_one)
  unfold shiftWeight
  by_cases hij : i = j
  · subst j
    simp [hp, MulChar.map_zero]
    field_simp
  have ha : (i : ZMod ℓ) - j ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    apply hij
    simpa only [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] using congrArg ZMod.val he
  rw [orthogonal_active ha hp]
  simp only [hij, ↓reduceIte]
  split <;> push_cast <;> field_simp <;> ring

private theorem quarterPair_eq (i j : ℕ) :
    (quarterPair i j : ℂ) = (conj (Complex.I^i) * Complex.I^j +
        conj ((-Complex.I)^i) * (-Complex.I)^j) / 2 := by
  have h := Complex.add_conj (conj (Complex.I^i) * Complex.I^j)
  rw [map_mul, starRingEnd_self_apply, map_pow, Complex.conj_I,
    Complex.ofReal_mul, Complex.ofReal_ofNat] at h
  unfold quarterPair
  simp only [map_pow, map_neg, Complex.conj_I, neg_neg] at *
  rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0), mul_comm]
  exact h.symm

private theorem quarterPair_diag (i : ℕ) : quarterPair i i = 1 := by
  rw [quarterPair, Complex.conj_mul', norm_pow, Complex.norm_I]
  simp

private theorem quarterPair_sum (H : ℕ) :
    ∑ i ∈ range H, ∑ j ∈ range H, quarterPair i j = ‖∑ j ∈ range H, Complex.I^j‖^2 := by
  unfold quarterPair
  simp_rw [← Complex.re_sum, ← mul_sum]
  rw [← sum_mul, ← map_sum, Complex.conj_mul']
  simp [← Complex.ofReal_pow]

private theorem diagonal_sum (H ℓ : ℕ) :
    ∑ i ∈ range H, ∑ j ∈ range H, (quarterPair i j : ℂ) *
        (((if i = j then (ℓ : ℂ) else 0) - 1) / (ℓ - 1 : ℂ)^2) =
        (primeMain H ℓ : ℂ) := by
  simp_rw [← mul_div_assoc, ← sum_div, mul_sub, mul_one, sum_sub_distrib]
  unfold primeMain
  rw [← quarterPair_sum]
  push_cast
  congr 2
  simp [mul_ite, quarterPair_diag]
  conv_rhs => rw [mul_comm, ← nsmul_eq_mul, ← card_range H, ← sum_const]
  exact sum_congr rfl fun i hi ↦ by simp [mem_range.mp hi]

omit [Fintype (ActiveCharacter ℓ)] in
private theorem characterPair_sum (H : ℕ) (χ : DirichletCharacter ℂ ℓ) :
    (∑ i ∈ range H, ∑ j ∈ range H,
      (quarterPair i j : ℂ) * conj (χ ((i : ZMod ℓ) - j))) =
      conj ((characterWindow χ H Complex.I + characterWindow χ H (-Complex.I)) / 2) := by
  apply (starRingEnd ℂ).injective
  rw [starRingEnd_self_apply]
  simp only [map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  simp only [characterWindow, ← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [quarterPair_eq]
  ring

private theorem shift_sum {H p : ℕ} (hl : H ≤ ℓ) (hp : (p : ZMod ℓ) ≠ 0) :
    ∑ i ∈ range H, ∑ j ∈ range H, (quarterPair i j : ℂ) * shiftWeight ℓ p i j =
      (primeMain H ℓ : ℂ) - (ℓ : ℂ) / (ℓ - 1 : ℂ)^2 * ∑ χ : ActiveCharacter ℓ,
        χ.val p * conj ((characterWindow χ.val H Complex.I +
          characterWindow χ.val H (-Complex.I)) / 2) := by
  rw [← diagonal_sum]
  simp_rw [← characterPair_sum, mul_sum]
  conv_rhs =>
    rhs
    rw [sum_comm]
    arg 2
    ext
    rw [sum_comm]
  simp_rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [shiftWeight_eq hp ((mem_range.mp hi).trans_le hl) ((mem_range.mp hj).trans_le hl),
    mul_sub, mul_sum, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ ↦ by ring

theorem primeKernelLaw_proof : primeKernelLaw := by
  intro X Z H q m hq hh hl hx
  let : Fact q.Prime := ⟨hq⟩
  let : Fintype (ActiveCharacter q) := Fintype.ofFinite _
  refine ⟨primeMain_leading hh hl, ?_⟩
  unfold primeKernel centeredCount modulusRemainder centeredTwist
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_intCast, sum_mul, mul_sum]
  conv_rhs =>
    rhs
    rw [sum_comm]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hi,hp⟩ := mem_filter.mp hp
  have hn : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_prime hp]
    exact not_or.mpr ⟨hq.ne_one, (hx.trans_le (mem_Ico.mp hi).1).ne⟩
  conv_lhs => simp only [← mul_sum]
  rw [shift_sum hl hn, mul_sub, mul_sum, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ ↦ by ring

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.primeKernelLaw_proof
