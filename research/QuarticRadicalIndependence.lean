/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-! # Positive fourth powers in the Gaussian rationals -/

namespace RokickiConstant.QuarticNonresidue
open QuadraticAlgebra

/-- Gaussian rationals represented in the basis one, i. -/
abbrev GaussianRat := QuadraticAlgebra ℚ (-1) 0

instance : Fact (∀ r : ℚ, r^2 ≠ -1 + 0*r) := ⟨fun r ↦ by nlinarith [sq_nonneg r]⟩

/-- A positive rational with a Gaussian rational fourth root has a rational fourth root. -/
theorem rational_fourth_root_of_gaussian {r : ℚ} (hr : 0 < r) {z : GaussianRat}
    (hz : z^4 = QuadraticAlgebra.C r) : ∃ a : ℚ, a^4 = r := by
  have he : (z*z)*(z*z) = QuadraticAlgebra.C r := by rw [← hz]; ring
  have imzero (w : GaussianRat) (hw : w*w = QuadraticAlgebra.C r) : w.im = 0 := by
    have hre := congrArg QuadraticAlgebra.re hw
    have him := congrArg QuadraticAlgebra.im hw
    simp at hre him
    have hp : w.re * w.im = 0 := by linarith
    rcases mul_eq_zero.mp hp with e | e
    · rw [e] at hre
      nlinarith [sq_nonneg w.im]
    · exact e
  have hi := imzero (z*z) he
  simp at hi
  have hp : z.re * z.im = 0 := by linarith
  have hre := congrArg QuadraticAlgebra.re he
  rcases mul_eq_zero.mp hp with e | e
  · refine ⟨z.im, ?_⟩
    simp [e] at hre
    nlinarith
  · refine ⟨z.re, ?_⟩
    simp [e] at hre
    nlinarith

/-- Each rational prime, including two, contributes a full cyclic fourth-power class.
For a square-root test use exponent twice the mixed character coordinate. -/
theorem four_dvd_exponents_of_gaussian_fourth {ι : Type*} [Fintype ι] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (e : ι → ℕ) {z : GaussianRat}
    (hz : z^4 = QuadraticAlgebra.C ((∏ i, p i ^ e i : ℕ) : ℚ)) (i : ι) : 4 ∣ e i := by
  classical
  let N := ∏ j, p j ^ e j
  have hN : 0 < N := Finset.prod_pos fun j _ ↦ pow_pos (hp j).pos _
  obtain ⟨a,ha⟩ := rational_fourth_root_of_gaussian (by exact_mod_cast hN) hz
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
  change (4:ℤ) * padicValRat (p i) a = (N.factorization (p i) : ℤ) at H
  rw [hfac] at H
  exact_mod_cast (show (4:ℤ) ∣ (e i:ℤ) from ⟨_,H.symm⟩)

end RokickiConstant.QuarticNonresidue
