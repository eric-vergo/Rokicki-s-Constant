/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MahlerFiniteDenominatorTargets
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Finiteness.Cardinality

/-! # Denominator clearing by finite polynomial quotients -/

namespace RokickiConstant

open Polynomial
open scoped Polynomial

/-- A polynomial with nonzero constant term over a finite field divides a polynomial
of the form `1 - X ^ N` with `N` positive. -/
theorem exists_dvd_one_sub_X_pow {K : Type*} [Field K] [Finite K] {D : K[X]}
    (hD : D.coeff 0 ≠ 0) : ∃ N : ℕ, 0 < N ∧ D ∣ 1 - X ^ N := by
  have hd : D ≠ 0 := fun h ↦ hD (by simp [h])
  have : Module.Finite K (AdjoinRoot D) := Module.Finite.of_basis (AdjoinRoot.powerBasis hd).basis
  have : Finite (AdjoinRoot D) := Module.finite_of_finite K
  let m := AdjoinRoot.mk D
  have hsum : m X * m D.divX + m (C (D.coeff 0)) = 0 := by
    rw [← map_mul, ← map_add, X_mul_divX_add, AdjoinRoot.mk_self]
  have hinv : m (C (D.coeff 0)) * m (C (D.coeff 0)⁻¹) = 1 := by
    rw [← map_mul, ← C_mul, mul_inv_cancel₀ hD, C_1, map_one]
  have hu : IsUnit (m X) := by
    refine IsUnit.of_mul_eq_one (-(m D.divX * m (C (D.coeff 0)⁻¹))) ?_
    rw [mul_neg, ← mul_assoc, ← neg_mul]
    have he := eq_neg_of_add_eq_zero_left hsum
    rw [he]
    simpa using hinv
  obtain ⟨u, hu⟩ := hu
  let N := orderOf u
  have hN : 0 < N := (isOfFinOrder_of_finite u).orderOf_pos
  have hpow : m X ^ N = 1 := by
    rw [← hu, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  refine ⟨N, hN, AdjoinRoot.mk_eq_zero.mp ?_⟩
  change m (1 - X ^ N) = 0
  rw [map_sub, map_one, map_pow, hpow, sub_self]

/-- In characteristic `p` dividing the radix, every positive dilation carries the
factor `H` to a polynomial divisible by `D * H`. -/
theorem finiteMahlerDenominator_of_charP {K : Type*} [Field K] [Finite K] {p b : ℕ}
    [CharP K p] (hp : p.Prime) (hpb : p ∣ b) {D : K[X]} (hD : D.coeff 0 ≠ 0) :
    ∃ H : K[X], H.coeff 0 ≠ 0 ∧ ∀ j, D * H ∣ expand K (b ^ (j + 1)) H := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨N, hN, hdiv⟩ := exists_dvd_one_sub_X_pow (K := K) (D := D) hD
  let H : K[X] := 1 - X ^ N
  refine ⟨H, by simp [H, coeff_X_pow, hN.ne], ?_⟩
  intro j
  have hpdiv : p ∣ b ^ (j + 1) := by rw [pow_succ]; exact dvd_mul_of_dvd_right hpb _
  obtain ⟨m, hm⟩ := hpdiv
  have hDH : D ∣ H := hdiv
  have hH : H ^ p = 1 - (X : K[X]) ^ (N * p) := by
    change (1 - (X : K[X]) ^ N) ^ p = _
    rw [sub_pow_char, one_pow, ← pow_mul]
  have he : expand K (b ^ (j + 1)) H = 1 - ((X : K[X]) ^ (N * p)) ^ m := by
    change expand K (b ^ (j + 1)) (1 - X ^ N) = _
    rw [map_sub, map_one, map_pow, expand_X, hm, ← pow_mul, ← pow_mul]
    rw [show p * m * N = N * p * m by ac_rfl]
  calc
    D * H ∣ H ^ 2 := by rw [pow_two]; exact mul_dvd_mul hDH (dvd_refl H)
    _ ∣ H ^ p := pow_dvd_pow _ hp.two_le
    _ ∣ expand K (b ^ (j + 1)) H := by
      rw [hH, he]
      exact one_sub_dvd_one_sub_pow _ _

/-- The denominator theorem for the prime field. -/
theorem finiteMahlerDenominator {p b : ℕ} (hp : p.Prime) (hpb : p ∣ b) (_hb : 2 ≤ b)
    {D : (ZMod p)[X]} (hD : D.coeff 0 ≠ 0) : FiniteMahlerDenominator p b D := by
  have : Fact p.Prime := ⟨hp⟩
  exact finiteMahlerDenominator_of_charP hp hpb hD

end RokickiConstant

#print axioms RokickiConstant.finiteMahlerDenominator
