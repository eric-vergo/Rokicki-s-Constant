/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionInverse

/-! # Affine inverses preserve degree and have bounded conjugates -/

open Polynomial NumberField
namespace RokickiConstant.SparseDeletion

theorem low_degree_nonzero {β : ℝ} {P : ℤ[X]} {s t : ℕ} (u : ℤ)
    (hs : 0 < s) (ht : 0 < t) (hn : P ≠ 0) (hp : P.natDegree < (minpoly ℚ β).natDegree) :
    P.eval₂ (Int.castRingHom ℝ) ((t*β-u)/s) ≠ 0 := by
  let g := Int.castRingHom ℚ
  let p := C ((t : ℚ)/s) * X + C (-(u : ℚ)/s)
  have hd : p.natDegree = 1 := by
    unfold p
    rw [natDegree_add_C, natDegree_C_mul_X _ (by positivity)]
  have hz : (P.map g).comp p ≠ 0 := by
    intro h
    rcases comp_eq_zero_iff.mp h with h | h
    · exact hn ((Polynomial.map_eq_zero_iff (show Function.Injective g from Int.cast_injective)).mp h)
    · have hu := congrArg natDegree h.2
      simp [hd] at hu
  intro h
  have he : aeval β p = (t*β-u)/s := by
    simp [p]
    field_simp
    ring
  have hv : aeval β ((P.map g).comp p) = 0 := by
    rw [aeval_comp, he, ← aeval_eq_aeval_map (φ := g) (by ext; simp [g]) P _,
      aeval_def, show algebraMap ℤ ℝ = Int.castRingHom ℝ by ext; simp]
    exact h
  have hl := natDegree_le_of_dvd (minpoly.dvd ℚ β hv) hz
  rw [natDegree_comp, hd, mul_one,
    natDegree_map_eq_of_injective (show Function.Injective g from Int.cast_injective)] at hl
  exact hp.not_ge hl

variable {K : Type} [Field K] [NumberField K]

theorem inverse_house {s t : ℕ} (hs : 0 < s) (ht : t ≤ s)
    {u : ℤ} (hu : |(u : ℝ)| ≤ 4*s) (z : K) :
    house (((t : K)*z-u)/s) ≤ house z + 4 := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < s by positivity)
  rw [← house_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hs.ne'), sub_eq_add_neg]
  refine (house_add_le _ _).trans ?_
  rw [house_nat_mul, ← Int.cast_neg, house_intCast, Int.cast_abs, Int.cast_neg,
    abs_neg, mul_add, mul_comm _ 4]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (house_nonneg _)) hu

omit [NumberField K] in
theorem inverse_integral [CharZero K] {s t b : ℕ} (hs : 0 < s) (u : ℤ) {z : K}
    (hz : IsIntegral ℤ ((b : K)*z)) :
    IsIntegral ℤ (((b*s : ℕ) : K) * (((t : K)*z-u)/s)) := by
  rw [Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hs.ne'), mul_sub,
    mul_left_comm]
  exact ((isIntegral_natCast _).mul hz).sub
    ((isIntegral_natCast _).mul (isIntegral_intCast _))

end RokickiConstant.SparseDeletion
