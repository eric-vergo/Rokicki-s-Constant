/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.SexticRadicalTargets
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-! # Sixth-power descent using the quadratic norm -/

namespace RokickiConstant.SexticNonresidue
open QuadraticAlgebra

instance : Fact (∀ r : ℚ, r^2 ≠ -3 + 0*r) := ⟨fun r ↦ by nlinarith [sq_nonneg r]⟩

/-- A primitive sixth root in the quadratic basis one and √−3. -/
def sixthRoot : EisensteinRat := ⟨1/2,1/2⟩

theorem sixthRoot_primitive : IsPrimitiveRoot sixthRoot 6 := by
  apply IsPrimitiveRoot.mk_of_lt _ (by decide)
  · apply QuadraticAlgebra.ext <;> norm_num [sixthRoot,pow_succ]
  · intro j hpos hlt hj
    have h := congrArg QuadraticAlgebra.re hj
    interval_cases j <;> norm_num [sixthRoot,pow_succ] at h


/-- Both a rational square root and a rational cube root follow from the same
sixth root. Their quotient is a rational sixth root. -/
theorem positiveSixthDescent_proof : positiveSixthDescent := by
  intro r hr z hz
  let w := z^3
  have hw : w*w = QuadraticAlgebra.C r := by rw [← hz]; dsimp [w]; ring
  have hre := congrArg QuadraticAlgebra.re hw
  have him := congrArg QuadraticAlgebra.im hw
  simp at hre him
  have hi : w.im = 0 := by
    rcases mul_eq_zero.mp (show w.re*w.im = 0 by linarith) with h | h
    · rw [h] at hre
      nlinarith [sq_nonneg w.im]
    · exact h
  have hs : w.re ^ 2 = r := by rw [hi] at hre; nlinarith
  have hc : z.norm ^ 3 = r := by
    rw [← map_pow]
    change w.norm = r
    simpa [QuadraticAlgebra.norm_def,hi,pow_two] using hs
  have hn : z.norm ≠ 0 := fun h ↦ by rw [h] at hc; norm_num at hc; linarith
  refine ⟨w.re / z.norm,?_⟩
  rw [div_pow, div_eq_iff (pow_ne_zero _ hn),
    show w.re^6 = (w.re^2)^3 by ring,
    show z.norm^6 = (z.norm^3)^2 by ring, hs, hc]
  ring

/-- A mixed positive sixth-power relation forces divisibility of every prime exponent, including at 3. -/
theorem six_dvd_exponents_of_eisenstein_sixth {ι : Type*} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (e : ι → ℕ) {z : EisensteinRat}
    (hz : z^6 = QuadraticAlgebra.C ((∏ i, p i ^ e i : ℕ) : ℚ)) (i : ι) : 6 ∣ e i := by
  classical
  let N := ∏ j, p j ^ e j
  have hN : 0 < N := Finset.prod_pos fun j _ ↦ pow_pos (hp j).pos _
  obtain ⟨a,ha⟩ := positiveSixthDescent_proof (by exact_mod_cast hN) z hz
  have hfac : N.factorization (p i) = e i := by
    rw [Nat.factorization_prod_apply (fun j _ ↦ pow_ne_zero _ (hp j).ne_zero)]
    rw [Finset.sum_eq_single i]
    · simp [Nat.factorization_pow, (hp i).factorization]
    · intro j hj hji
      simp [Nat.factorization_pow, (hp j).factorization, hinj.ne hji]
    · simp
  let _ : Fact (p i).Prime := ⟨hp i⟩
  have H := congrArg (padicValRat (p i)) ha
  rw [padicValRat.pow, padicValRat.of_nat] at H
  first | rw [Nat.multiplicity_eq_factorization (hp i)] at H
        | rw [padicValNat_def hN.ne', Nat.multiplicity_eq_factorization (hp i) hN.ne'] at H
  change (6:ℤ) * padicValRat (p i) a = (N.factorization (p i) : ℤ) at H
  rw [hfac] at H
  exact_mod_cast (show (6:ℤ) ∣ (e i:ℤ) from ⟨_,H.symm⟩)

/-- Mixed sixth-power classes of rational primes are independent in the
canonical cyclotomic field, including the ramified primes two and three. -/
theorem six_dvd_exponent_of_cyclotomic {ι : Type*} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (e : ι → ℕ)
    {z : CyclotomicField 6 ℚ} (hz : z^6 = ∏ j, (p j : CyclotomicField 6 ℚ)^e j)
    (i : ι) : 6 ∣ e i := by
  let K := CyclotomicField 6 ℚ
  let : Algebra ℚ K := CyclotomicField.algebra 6 ℚ
  let ζ := IsCyclotomicExtension.zeta_spec 6 ℚ K
  let φ : K →ₐ[ℚ] EisensteinRat :=
    (ζ.embeddingsEquivPrimitiveRoots EisensteinRat (Polynomial.cyclotomic.irreducible_rat (by decide))).symm
      ⟨sixthRoot,(mem_primitiveRoots (by decide)).mpr sixthRoot_primitive⟩
  apply six_dvd_exponents_of_eisenstein_sixth p hp hinj e (z := φ z) _ i
  rw [← map_pow, hz, map_prod, QuadraticAlgebra.C_eq_algebraMap]
  push_cast
  apply Finset.prod_congr rfl
  intro j _
  rw [map_pow]
  exact congrArg (fun x : EisensteinRat ↦ x ^ e j) (map_natCast φ (p j))

end RokickiConstant.SexticNonresidue
