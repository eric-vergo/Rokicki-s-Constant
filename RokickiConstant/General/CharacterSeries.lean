/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import RokickiConstant.General.CharacterValues
import RokickiConstant.General.ClassSeries

/-! # Formal character series of the primes are linearly independent over rational functions

Let `K` be any field, of any characteristic. For a modulus `q ≥ 1` and the primes `r₀ < r₁ < ⋯`
coprime to `q`, the character series of a Dirichlet character `χ` modulo `q` with values in `K` is
`X ∑ₙ χ(rₙ) Xⁿ = ∑ₙ χ(rₙ) X ^ (n + 1)` in `K⟦X⟧`. Under Shiu's theorem the character series of the
distinct `K`-valued Dirichlet characters are linearly independent over `K(X)`.

## The argument

The character series of `χ` is `∑ᵤ χ(u) Fᵤ`, where `Fᵤ` is the class series of the unit `u`
(`RokickiConstant.X_mul_mk_comp_eq_sum_smul_classSeries`). Under Shiu's theorem the `Fᵤ` are
independent over `K(X)` (`RokickiConstant.ShiuHypothesis.linearIndependent_classSeries_ratFunc`),
so `w ↦ ∑ᵤ w u Fᵤ` is an injective `K(X)`-linear map on the `K(X)`-valued functions on the units.
Composing a homomorphism `(ZMod q)ˣ →* K` with `K → K(X)` keeps distinct homomorphisms distinct,
and Dedekind's theorem (`linearIndependent_monoidHom`) over `K(X)` makes the composites
independent in that space. No completeness of the character table is used, so the statement
holds even when `K` has few roots of unity.

## Main results

* `RokickiConstant.linearIndependent_X_mul_mk_monoidHom_ratFunc`: for a finite monoid in which
  every element has runs of every length in `u`, the series `X ∑ₙ χ(u n) Xⁿ` of the distinct
  homomorphisms `χ` to `K` are linearly independent over `K(X)`.
* `RokickiConstant.ShiuHypothesis.linearIndependent_characterSeries_ratFunc`: under Shiu's
  theorem, the character series of the distinct `K`-valued Dirichlet characters modulo `q` are
  linearly independent over `K(X)`.
-/

open PowerSeries
open scoped RatFunc LaurentSeries

namespace RokickiConstant

variable {K : Type*} [Field K]

/-- The series `X ∑ₙ f(u n) Xⁿ` is the combination `∑ₐ f(a) Fₐ` of the class series. -/
theorem X_mul_mk_comp_eq_sum_smul_classSeries {α : Type*} [Fintype α] [DecidableEq α]
    (u : ℕ → α) (f : α → K) :
    (X * mk fun n ↦ f (u n) : K⟦X⟧) = ∑ a, f a • classSeries K u a := by
  ext (_ | n)
  · simp
  · rw [coeff_succ_X_mul, coeff_mk, map_sum,
      Finset.sum_eq_single (u n) (fun a _ ha ↦ by simp [Ne.symm ha]) (by simp)]
    simp

/-- For `c ∈ K` and a power series `F`, the scalar `c` acts on `F` in `K⸨X⸩` through `K(X)` as it
does in `K⟦X⟧`. -/
theorem algebraMap_smul_coe (c : K) (F : K⟦X⟧) :
    algebraMap K (RatFunc K) c • (F : K⸨X⸩) = ((c • F : K⟦X⟧) : K⸨X⸩) := by
  have h := RatFunc.coe_coe (Polynomial.C c)
  rw [Polynomial.coe_C, PowerSeries.coe_C, RatFunc.coePolynomial_eq_algebraMap,
    RatFunc.algebraMap_C] at h
  rw [Algebra.smul_def, RatFunc.algebraMap_eq_C, ← h, HahnSeries.C_mul_eq_smul]
  exact (PowerSeries.coe_smul c F).symm

/-- **Character series of a finite monoid over `K(X)`.** Let `G` be a finite monoid and `u` a
sequence in `G` in which every element has runs of every length. The series `X ∑ₙ χ(u n) Xⁿ` of
the distinct homomorphisms `χ : G →* K` are linearly independent over `K(X)`, for every field
`K`. -/
theorem linearIndependent_X_mul_mk_monoidHom_ratFunc {G : Type*} [Monoid G] [Finite G]
    {u : ℕ → G} (h : ∀ a L, ∃ N, ∀ i < L, u (N + i) = a) :
    LinearIndependent (RatFunc K) fun χ : G →* K ↦
      ((X * mk fun n ↦ χ (u n) : K⟦X⟧) : K⸨X⸩) := by
  classical
  have := Fintype.ofFinite G
  have hL : LinearIndependent (RatFunc K) fun a ↦ (classSeries K u a : K⸨X⸩) :=
    linearIndependent_classSeries_ratFunc_of_forall h
  have hker : LinearMap.ker (Fintype.linearCombination (RatFunc K)
      fun a ↦ (classSeries K u a : K⸨X⸩)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 hL)
  have hinj : Function.Injective fun χ : G →* K ↦
      (algebraMap K (RatFunc K) : K →* RatFunc K).comp χ := fun χ χ' hχ ↦
    MonoidHom.ext fun a ↦ (algebraMap K (RatFunc K)).injective (DFunLike.congr_fun hχ a)
  have e : (fun χ : G →* K ↦ ((X * mk fun n ↦ χ (u n) : K⟦X⟧) : K⸨X⸩)) =
      (Fintype.linearCombination (RatFunc K) (fun a ↦ (classSeries K u a : K⸨X⸩)) ∘
        fun χ : G →* RatFunc K ↦ (χ : G → RatFunc K)) ∘
      fun χ : G →* K ↦ (algebraMap K (RatFunc K) : K →* RatFunc K).comp χ := by
    funext χ
    rw [Function.comp_apply, Function.comp_apply, Fintype.linearCombination_apply,
      X_mul_mk_comp_eq_sum_smul_classSeries, map_sum]
    simp only [← algebraMap_smul_coe]
    rfl
  rw [e]
  exact ((linearIndependent_monoidHom G (RatFunc K)).map' _ hker).comp _ hinj

namespace ShiuHypothesis

variable (K) {q : ℕ} [NeZero q]

/-- **Formal character series over `K(X)`.** Under Shiu's theorem, for every field `K`, the
series `X ∑ₙ χ(rₙ) Xⁿ = ∑ₙ χ(rₙ) X ^ (n + 1)` of the distinct `K`-valued Dirichlet characters
`χ` modulo `q` are linearly independent over `K(X)`. Here `r₀ < r₁ < ⋯` are the primes coprime
to `q`. -/
theorem linearIndependent_characterSeries_ratFunc (h : ShiuHypothesis q) :
    LinearIndependent (RatFunc K) fun χ : DirichletCharacter K q ↦
      ((X * mk fun n ↦ χ (coprimePrime q n) : K⟦X⟧) : K⸨X⸩) := by
  convert (linearIndependent_X_mul_mk_monoidHom_ratFunc (K := K) h.exists_run).comp _
    unitsMonoidHom_injective using 1
  funext χ
  simp only [Function.comp_apply, unitsMonoidHom_apply, coe_coprimePrimeUnit]

end ShiuHypothesis

end RokickiConstant
