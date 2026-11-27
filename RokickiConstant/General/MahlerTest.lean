/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.5
-/
import RokickiConstant.General.GeneratingSeries
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! # Excluding bounded first-order Mahler equations

A first-order Mahler equation for a power series `F` is a relation
`A(z) F(z) + B(z) F(z ^ 2) = C(z)` with polynomial coefficients. Bounding the degrees of
`A`, `B` and `C` turns the equation into finitely many linear equations in the coefficients of
`A` and `B`, one for each power of `z` beyond the degree of `C`. If some square choice of these
equations has nonzero determinant, then only the zero relation survives.

This file proves that general criterion and applies it to the series of the odd-prime digits
`digitSeriesCoeff`. The digits are read from an explicit table of the primes up to `103`, each of
which is certified in the kernel to be the prime of its index. An integer left inverse of the
resulting `18 × 18` coefficient matrix then excludes every relation in which all three
polynomials have degree at most `8`.

This is a negative result for a bounded family of equations only; it says nothing about
equations of higher degree or about transcendence.

## Main results

* `RokickiConstant.eq_zero_of_mahler_of_det_ne_zero`: a nonsingular coefficient minor excludes
  every bounded first-order Mahler relation.
* `RokickiConstant.digitSeriesCoeff_eq_digitPrefix`: the first twenty-seven coefficients of the
  digit series agree with an explicit list.
* `RokickiConstant.digitSeries_mahler_eq_zero`: over any field of characteristic zero, every
  relation `A F + B F(z ^ 2) = C` for the digit series with all degrees at most `8` is zero.
-/

open Polynomial Finset
open scoped Matrix

namespace RokickiConstant

section General

variable {R : Type*} [CommRing R]

/-- The coefficients of the dilated series `F(z ^ 2)` in terms of those of `F`. -/
def dilatedCoeff (f : ℕ → R) (n : ℕ) : R := if 2 ∣ n then f (n / 2) else 0

theorem coeff_expand_two_mk (f : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.expand 2 two_ne_zero (PowerSeries.mk f)) =
      dilatedCoeff f n := by
  rw [PowerSeries.coeff_expand, dilatedCoeff, PowerSeries.coeff_mk]

/-- Beyond the degree bound of a polynomial factor, a coefficient of the product is a sum over
that bound. -/
theorem coeff_coe_mul_of_natDegree_le {A : R[X]} {d n : ℕ} (hA : A.natDegree ≤ d) (hn : d ≤ n)
    (G : PowerSeries R) :
    PowerSeries.coeff n ((A : PowerSeries R) * G) =
      ∑ i ∈ range (d + 1), A.coeff i * PowerSeries.coeff (n - i) G := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_coe]
  symm
  apply sum_subset (range_mono (by omega))
  intro i _ hi
  rw [coeff_eq_zero_of_natDegree_lt (by simp only [mem_range] at hi; omega), zero_mul]

/-- The linear equations of the Mahler ansatz with `A` and `B` of degree at most `d`. Row `j`
records the coefficient of `z ^ r j`; the columns carry the coefficients of `A` and then of
`B`. -/
def mahlerMatrix (f : ℕ → R) (d : ℕ) (r : Fin (d + 1) ⊕ Fin (d + 1) → ℕ) :
    Matrix (Fin (d + 1) ⊕ Fin (d + 1)) (Fin (d + 1) ⊕ Fin (d + 1)) R :=
  Matrix.of fun j ↦ Sum.elim (fun i ↦ f (r j - i)) (fun i ↦ dilatedCoeff f (r j - i))

/-- The unknowns of the Mahler ansatz: the coefficients of `A` and then of `B`. -/
def mahlerVector (A B : R[X]) (d : ℕ) : Fin (d + 1) ⊕ Fin (d + 1) → R :=
  Sum.elim (fun i ↦ A.coeff i) (fun i ↦ B.coeff i)

theorem mahlerMatrix_map {S : Type*} [CommRing S] (φ : R →+* S) (f : ℕ → R) (d : ℕ)
    (r : Fin (d + 1) ⊕ Fin (d + 1) → ℕ) :
    (mahlerMatrix f d r).map φ = mahlerMatrix (fun n ↦ φ (f n)) d r := by
  ext j (i | i) <;> simp [mahlerMatrix, dilatedCoeff, apply_ite φ]

/-- The coefficient matrix only reads the coefficients up to the largest row index. -/
theorem mahlerMatrix_congr {f g : ℕ → R} {d N : ℕ} {r : Fin (d + 1) ⊕ Fin (d + 1) → ℕ}
    (hfg : ∀ n ≤ N, f n = g n) (hr : ∀ j, r j ≤ N) :
    mahlerMatrix f d r = mahlerMatrix g d r := by
  ext j (i | i)
  · exact hfg _ (by have := hr j; omega)
  · simp only [mahlerMatrix, dilatedCoeff, Matrix.of_apply, Sum.elim_inr]
    split_ifs
    · exact hfg _ (by have := hr j; omega)
    · rfl

/-- A bounded Mahler relation makes the coefficient vector a null vector of every coefficient
matrix whose rows lie beyond the degrees. -/
theorem mahlerMatrix_mulVec_eq_zero {f : ℕ → R} {A B C : R[X]} {d e : ℕ}
    (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ d) (hC : C.natDegree ≤ e)
    (h : (A : PowerSeries R) * PowerSeries.mk f +
      (B : PowerSeries R) * PowerSeries.expand 2 two_ne_zero (PowerSeries.mk f) = C)
    {r : Fin (d + 1) ⊕ Fin (d + 1) → ℕ} (hr : ∀ j, d ≤ r j ∧ e < r j) :
    mahlerMatrix f d r *ᵥ mahlerVector A B d = 0 := by
  ext j
  have hj := congrArg (PowerSeries.coeff (r j)) h
  rw [map_add, coeff_coe_mul_of_natDegree_le hA (hr j).1,
    coeff_coe_mul_of_natDegree_le hB (hr j).1, Polynomial.coeff_coe,
    coeff_eq_zero_of_natDegree_lt (by have := (hr j).2; omega)] at hj
  simp only [PowerSeries.coeff_mk, coeff_expand_two_mk] at hj
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mahlerMatrix, mahlerVector,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  rw [← hj, Fin.sum_univ_eq_sum_range (fun i ↦ f (r j - i) * A.coeff i),
    Fin.sum_univ_eq_sum_range (fun i ↦ dilatedCoeff f (r j - i) * B.coeff i)]
  simp only [mul_comm]

/-- **A nonsingular coefficient minor excludes the bounded Mahler ansatz.** If the coefficient
matrix at rows beyond the degrees has nonzero determinant, then the only relation
`A F + B F(z ^ 2) = C` with `A`, `B` of degree at most `d` and `C` of degree at most `e` is the
zero relation. -/
theorem eq_zero_of_mahler_of_det_ne_zero {K : Type*} [Field K] {f : ℕ → K} {A B C : K[X]}
    {d e : ℕ} (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ d) (hC : C.natDegree ≤ e)
    (h : (A : PowerSeries K) * PowerSeries.mk f +
      (B : PowerSeries K) * PowerSeries.expand 2 two_ne_zero (PowerSeries.mk f) = C)
    {r : Fin (d + 1) ⊕ Fin (d + 1) → ℕ} (hr : ∀ j, d ≤ r j ∧ e < r j)
    (hdet : (mahlerMatrix f d r).det ≠ 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have hv := Matrix.eq_zero_of_mulVec_eq_zero hdet (mahlerMatrix_mulVec_eq_zero hA hB hC h hr)
  have hzero {P : K[X]} (hP : P.natDegree ≤ d) (hc : ∀ i : Fin (d + 1), P.coeff i = 0) :
      P = 0 := by
    ext n
    rw [coeff_zero]
    by_cases hn : n ≤ d
    · exact hc ⟨n, by omega⟩
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hA0 : A = 0 := hzero hA fun i ↦ congrFun hv (Sum.inl i)
  have hB0 : B = 0 := hzero hB fun i ↦ congrFun hv (Sum.inr i)
  refine ⟨hA0, hB0, ?_⟩
  subst hA0 hB0
  apply Polynomial.coe_injective (R := K)
  rw [← h]
  simp

/-- An integer left inverse up to a nonzero scalar certifies that the determinant is nonzero in
every field of characteristic zero. -/
theorem det_map_intCast_ne_zero_of_mul_eq_smul_one {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] [CharZero K] {L M : Matrix n n ℤ} {c : ℤ} (hc : c ≠ 0) (h : L * M = c • 1) :
    (M.map (Int.castRingHom K)).det ≠ 0 := by
  change ((Int.castRingHom K).mapMatrix M).det ≠ 0
  rw [← RingHom.map_det, eq_intCast, Int.cast_ne_zero]
  intro hM
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, hM, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at hd
  exact pow_ne_zero _ hc hd.symm

end General

section Digits

/-- The primes up to `103`, the prime of index `k` in position `k`. -/
def primeTable : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103]

/-- Each entry of the table is prime and has exactly its index many primes below it. -/
theorem primeTable_spec :
    ∀ k < 27, (primeTable.getD k 0).Prime ∧ Nat.count Nat.Prime (primeTable.getD k 0) = k := by
  decide +kernel

theorem nth_prime_eq_primeTable {k : ℕ} (hk : k < 27) :
    Nat.nth Nat.Prime k = primeTable.getD k 0 := by
  obtain ⟨hp, hc⟩ := primeTable_spec k hk
  conv_lhs => rw [← hc]
  exact Nat.nth_count hp

/-- The first twenty-seven Taylor coefficients of the digit series, the constant term first. -/
def digitPrefix : List ℤ :=
  [0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1]

/-- The explicit prefix is the genuine one: its entries are the residue bits of the primes of the
table. -/
theorem digitPrefix_spec :
    ∀ n < 27, 0 < n →
      digitPrefix.getD n 0 = if primeTable.getD n 0 % 4 = 3 then 1 else 0 := by
  decide +kernel

theorem digitSeriesCoeff_eq_digitPrefix {n : ℕ} (hn : n ≤ 26) :
    (digitSeriesCoeff n : ℤ) = digitPrefix.getD n 0 := by
  rcases n with _ | k
  · rfl
  · rw [digitPrefix_spec (k + 1) (by omega) (by omega), ← nth_prime_eq_primeTable (by omega),
      digitSeriesCoeff, Real.rokickiDigit]
    split_ifs <;> rfl

/-- The rows of the degree-eight minor: the coefficients of `z ^ 9` through `z ^ 26`. -/
def mahlerRows : Fin 9 ⊕ Fin 9 → ℕ := Sum.elim (fun i ↦ 9 + i) (fun i ↦ 18 + i)

/-- An integer left inverse of the degree-eight coefficient matrix, scaled by `220`. -/
def mahlerCertificate : Matrix (Fin 9 ⊕ Fin 9) (Fin 9 ⊕ Fin 9) ℤ :=
  let rows : List (List ℤ) :=
    [[88, -176, -132, -616, -308, -132, -484, -308, -132, 176, 0, 308, 528, 308, 176, 308, -88,
        132],
      [-64, -92, -4, -152, -56, -24, 32, -56, -24, 52, 60, 116, 56, 96, 32, 76, -56, -36],
      [13, -136, -147, -251, -298, -112, -254, -78, -112, 41, 60, 193, 353, 173, 186, 153, 32, -3],
      [-66, -88, -66, -198, -44, -176, -132, -44, 44, -22, 0, 154, 154, 154, 88, 154, -44, 66],
      [9, -128, -51, -123, -54, 24, -142, -54, 24, 113, -60, 49, 109, 69, 78, 89, 56, -19],
      [-103, 96, -3, 381, 178, 92, 354, 178, 92, -71, 100, -243, -343, -203, -86, -163, 68, -27],
      [132, -44, -88, -264, -132, -88, -176, -132, -88, 44, 0, 132, 132, 132, 44, 132, 88, 88],
      [11, 88, 11, -77, -66, -44, 22, -66, -44, -33, 0, 11, 11, 11, 22, 11, 44, 99],
      [97, -84, 37, -299, -142, -108, -186, -142, -108, 69, -60, 137, 197, 157, 34, 177, -32, 113],
      [-85, 60, 115, 355, 290, 140, 290, 290, 140, -65, -20, -145, -345, -285, -150, -205, -40,
        -65],
      [11, 88, 11, 363, 154, 176, 242, 154, 176, -33, 0, -209, -209, -209, -198, -209, 44, -121],
      [-105, 320, 155, 775, 410, 160, 630, 410, 160, -145, 40, -425, -685, -365, -250, -525, 80,
        -145],
      [99, 132, 99, 187, 66, 44, -22, 66, 44, -77, 0, -121, -121, -121, -22, -121, -44, 11],
      [1, 108, 141, 133, 214, 76, 82, -6, 76, 37, -80, -19, -159, -139, -138, -39, -116, -51],
      [-86, 172, 194, 662, 296, 284, 428, 296, 64, -102, 60, -346, -406, -366, -232, -386, 76,
        -234],
      [-17, 144, 23, 379, 102, 28, 146, 102, 28, -189, 40, -117, -157, -57, -74, -217, -8, -13],
      [35, 40, 95, 35, 230, 20, 10, 10, 20, -25, -160, -5, -65, -25, 10, -45, -100, -25],
      [-74, 148, 126, 498, 224, 316, 312, 224, 96, -98, -20, -354, -334, -274, -128, -194, 4,
        -186]]
  let idx : Fin 9 ⊕ Fin 9 → ℕ := Sum.elim (fun i ↦ i) (fun i ↦ 9 + i)
  Matrix.of fun k j ↦ (rows.getD (idx k) []).getD (idx j) 0

theorem mahlerCertificate_mul :
    mahlerCertificate * mahlerMatrix (fun n ↦ digitPrefix.getD n 0) 8 mahlerRows =
      (220 : ℤ) • 1 := by
  decide +kernel

/-- **No bounded first-order Mahler equation for the digit series.** Over any field of
characteristic zero, if `A F + B F(z ^ 2) = C` for the generating series `F` of the odd-prime
digits, with `A`, `B` and `C` of degree at most `8`, then `A`, `B` and `C` all vanish. -/
theorem digitSeries_mahler_eq_zero {K : Type*} [Field K] [CharZero K] {A B C : K[X]}
    (hA : A.natDegree ≤ 8) (hB : B.natDegree ≤ 8) (hC : C.natDegree ≤ 8)
    (h : (A : PowerSeries K) * PowerSeries.mk (fun n ↦ (digitSeriesCoeff n : K)) +
      (B : PowerSeries K) * PowerSeries.expand 2 two_ne_zero
        (PowerSeries.mk (fun n ↦ (digitSeriesCoeff n : K))) = C) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have hr : ∀ j, 8 ≤ mahlerRows j ∧ 8 < mahlerRows j := by
    rintro (i | i) <;> simp only [mahlerRows, Sum.elim_inl, Sum.elim_inr] <;> omega
  refine eq_zero_of_mahler_of_det_ne_zero hA hB hC h hr ?_
  have hM : mahlerMatrix (fun n ↦ (digitSeriesCoeff n : K)) 8 mahlerRows =
      (mahlerMatrix (fun n ↦ digitPrefix.getD n 0) 8 mahlerRows).map (Int.castRingHom K) := by
    rw [mahlerMatrix_map]
    refine mahlerMatrix_congr (N := 26) (fun n hn ↦ ?_) ?_
    · rw [eq_intCast, ← digitSeriesCoeff_eq_digitPrefix hn, Int.cast_natCast]
    · rintro (i | i) <;> simp only [mahlerRows, Sum.elim_inl, Sum.elim_inr] <;> omega
  rw [hM]
  exact det_map_intCast_ne_zero_of_mul_eq_smul_one (by norm_num) mahlerCertificate_mul

/-- In particular the digit series satisfies no nonzero relation `A F + B F(z ^ 2) = C` over `ℂ`
with all three polynomials of degree at most `2`. -/
theorem digitSeries_mahler_eq_zero_of_natDegree_le_two {A B C : ℂ[X]}
    (hA : A.natDegree ≤ 2) (hB : B.natDegree ≤ 2) (hC : C.natDegree ≤ 2)
    (h : (A : PowerSeries ℂ) * PowerSeries.mk (fun n ↦ (digitSeriesCoeff n : ℂ)) +
      (B : PowerSeries ℂ) * PowerSeries.expand 2 two_ne_zero
        (PowerSeries.mk (fun n ↦ (digitSeriesCoeff n : ℂ))) = C) :
    A = 0 ∧ B = 0 ∧ C = 0 :=
  digitSeries_mahler_eq_zero (by omega) (by omega) (by omega) h

end Digits

end RokickiConstant
