/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MahlerBecker
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Removing a monomial leading coefficient by separating the finite prefix
-/

open PowerSeries
open scoped Polynomial

namespace RokickiConstant

variable {K : Type} [Field K]

/-- Polynomial and power-series expansion agree under the coefficient inclusion. -/
theorem coe_polynomial_expand (b : ℕ) (hb : b ≠ 0) (P : K[X]) :
    ((Polynomial.expand K b P : K[X]) : PowerSeries K) = expand b hb (P : PowerSeries K) := by
  ext n
  simp only [Polynomial.coeff_coe, Polynomial.coeff_expand (Nat.pos_of_ne_zero hb),
    PowerSeries.coeff_expand]

/-- A normalized affine solution beyond a finite prefix witnesses regularity of every
solution of a recurrence whose leading polynomial is a power of the variable. -/
theorem exists_affineMahler_tail_of_monomial {b : ℕ} (hb : 2 ≤ b) {F : PowerSeries K}
    (a d : ℕ) (Q : K[X]) (P : Fin d → K[X])
    (h : X ^ a * F = (Q : PowerSeries K) + ∑ i, (P i : PowerSeries K) *
      expand (b ^ (i.val + 1)) (pow_ne_zero _ (by omega)) F) :
    ∃ (A : K[X]) (G : PowerSeries K), F = (A : PowerSeries K) + X ^ a * G ∧
      HasAffineMahlerEquation K b (by omega) G := by
  classical
  let A := trunc a F
  let G := mk fun n ↦ coeff (n + a) F
  have hF : F = (A : PowerSeries K) + X ^ a * G := by
    ext n
    simp only [map_add, Polynomial.coeff_coe, A, coeff_trunc, coeff_X_pow_mul']
    split_ifs <;> first | omega | simp_all [G, Nat.sub_add_cancel]
  let B (i : Fin d) := b ^ (i.val + 1)
  have hB (i : Fin d) : 2 ≤ B i :=
    (show 2 ≤ b from hb).trans (Nat.le_self_pow (by omega : i.val + 1 ≠ 0) b)
  let S (i : Fin d) : K[X] := P i * Polynomial.X ^ (B i * a - (a + a))
  let R : K[X] := Q + ∑ i, P i * Polynomial.expand K (B i) A - Polynomial.X ^ a * A
  let T := ∑ i, (S i : PowerSeries K) * expand (B i) (by have := hB i; omega) G
  have hterm (i : Fin d) : (P i : PowerSeries K) * expand (B i) (by have := hB i; omega) F =
      ((P i * Polynomial.expand K (B i) A : K[X]) : PowerSeries K) +
        X ^ (a + a) * ((S i : PowerSeries K) * expand (B i) (by have := hB i; omega) G) := by
    rw [hF, map_add, map_mul, map_pow, expand_X, ← pow_mul, mul_add,
      Polynomial.coe_mul, coe_polynomial_expand (B i) (by have := hB i; omega)]
    simp only [S, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
    have hh : a + a ≤ B i * a := by have := Nat.mul_le_mul_right a (hB i); omega
    rw [show (X ^ (B i * a) : PowerSeries K) = X ^ (a + a) * X ^ (B i * a - (a + a)) by
      rw [← pow_add, Nat.add_sub_of_le hh]]
    ring
  have hR : (R : PowerSeries K) = X ^ (a + a) * (G - T) := by
    change X ^ a * F = (Q : PowerSeries K) + ∑ i, (P i : PowerSeries K) *
      expand (B i) _ F at h
    simp_rw [hterm] at h
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    rw [hF, mul_add, ← mul_assoc, ← pow_add] at h
    simp only [R, Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_X]
    rw [mul_sub]
    dsimp [T]
    have hsum (f : Fin d → K[X]) :
        ((∑ i, f i : K[X]) : PowerSeries K) = ∑ i, (f i : PowerSeries K) := by
      simpa only [Polynomial.coeToPowerSeries.ringHom_apply] using
        map_sum Polynomial.coeToPowerSeries.ringHom f Finset.univ
    rw [hsum]
    linear_combination -h
  have hdvd : Polynomial.X ^ (a + a) ∣ R := by
    rw [Polynomial.X_pow_dvd_iff]
    have hs := PowerSeries.X_pow_dvd_iff.mp (show X ^ (a + a) ∣ (R : PowerSeries K)
      from ⟨_, hR⟩)
    exact fun n hn ↦ by simpa only [Polynomial.coeff_coe] using hs n hn
  obtain ⟨C, hC⟩ := hdvd
  refine ⟨A, G, hF, d, C, S, ?_⟩
  have hx : (X ^ (a + a) : PowerSeries K) ≠ 0 := pow_ne_zero _ X_ne_zero
  rw [hC, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X] at hR
  have he := mul_left_cancel₀ hx hR
  change G = (C : PowerSeries K) + T
  rw [he, sub_add_cancel]

/-- A monomial-leading affine Mahler equation gives finite kernel rank after any
polynomial multiplication. -/
theorem fg_radixKernel_of_monomial {b : ℕ} (hb : 2 ≤ b) {F : PowerSeries K}
    (a d : ℕ) (Q : K[X]) (P : Fin d → K[X]) (H : K[X])
    (h : X ^ a * F = (Q : PowerSeries K) + ∑ i, (P i : PowerSeries K) *
      expand (b ^ (i.val + 1)) (pow_ne_zero _ (by omega)) F) :
    (Submodule.span K (radixKernel b fun n ↦ coeff n ((H : PowerSeries K) * F))).FG := by
  obtain ⟨A, G, hF, hG⟩ := exists_affineMahler_tail_of_monomial hb a d Q P h
  have hrs := hG.fg_radixKernel_polynomial hb (H * A) (H * Polynomial.X ^ a)
  rw [hF, mul_add, ← mul_assoc]
  simpa only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X] using hrs

end RokickiConstant
