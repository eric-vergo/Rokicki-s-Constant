/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeWindowTargets

/-! # From the prime kernel to products of physical prime windows -/

open Finset
open scoped ComplexConjugate
namespace RokickiConstant.MarkedMoments

private theorem quarter_translate (x i j : ℕ) :
    quarterPair i j = (conj (Complex.I^(x+i)) * Complex.I^(x+j)).re := by
  rw [quarterPair, pow_add, pow_add, map_mul, mul_mul_mul_comm,
    Complex.conj_mul', norm_pow, Complex.norm_I, one_pow]
  simp

private theorem phase_eq (x i j : ℕ) (m : ℝ) (hp : (x+i).Prime) (hx : 3 ≤ x+i) :
    ((ZMod.χ₄ (x+i : ℕ) : ℝ) - m) * (Complex.I^(x+j)).im =
      (1 - m * (ZMod.χ₄ (x+i : ℕ) : ℝ)) * quarterPair i j := by
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  rw [quarter_translate, Complex.I_pow_eq_pow_mod (x+i)]
  rcases (show (x+i) % 4 = 1 ∨ (x+i) % 4 = 3 by omega) with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h, h, pow_one]
    simp
  · rw [ZMod.χ₄_nat_three_mod_four h, h, Complex.I_pow_three]
    simp
    ring

private theorem weight_eq (ℓ x i j : ℕ) :
    primeWeight ℓ (x+j) = shiftWeight ℓ (x+i) i j := by
  have he : ℓ ∣ x+j ↔ ((x+i : ℕ) : ZMod ℓ) = i - (j : ZMod ℓ) := by
    rw [← ZMod.natCast_eq_zero_iff, eq_sub_iff_add_eq, Nat.cast_add, Nat.cast_add,
      add_right_comm, add_eq_right]
  simp only [primeWeight, shiftWeight, he]

private theorem sum_starts {p Z H : ℕ} (hp : p < Z) (hh : H ≤ p) (f : ℕ → ℝ) :
    ∑ x ∈ range Z with x ≤ p ∧ p < x + H, f x = ∑ i ∈ range H, f (p-i) := by
  apply sum_bij fun x _ ↦ p-x
  · intro x hx
    simp only [mem_filter, mem_range] at hx ⊢
    omega
  · intro x hx y hy
    simp only [mem_filter, mem_range] at hx hy
    omega
  · intro i hi
    refine ⟨p-i, ?_, ?_⟩ <;> simp only [mem_filter, mem_range] at hi ⊢ <;> omega
  · intro x hx
    simp only [mem_filter, mem_range] at hx
    congr 1
    omega

theorem primeWindowLaw_proof : primeWindowLaw := by
  intro X Z H m hx hh
  unfold primeSegment primeKernel
  simp_rw [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hi,hp⟩ := mem_filter.mp hp
  obtain ⟨hx',hz⟩ := mem_Ico.mp hi
  rw [← sum_filter, sum_starts hz (hh.trans hx')]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have hl := (mem_range.mp hi).le.trans (hh.trans hx')
  generalize he : p-i = x
  have he' : p = x+i := by omega
  subst p
  unfold primeProbe
  simp only [mul_sum, Complex.im_sum]
  apply sum_congr rfl
  intro ℓ _
  apply sum_congr rfl
  intro j _
  rw [← mul_assoc (Complex.I^x), ← pow_add, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
  rw [← mul_assoc, phase_eq x i j m hp (hx.trans hx'), weight_eq ℓ x i j, mul_assoc]

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.primeWindowLaw_proof
