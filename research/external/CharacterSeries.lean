/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import research.external.Shiu
import RokickiConstant.General.Automatic
import RokickiConstant.General.CharacterSeries

/-! # Dirichlet characters along the primes, unconditionally

This file is checked on Lean v4.33.0 against the public formal proof
`MaynardBFT.consecutive_primes` of the bounded-span theorem of Banks, Freiberg and
Turnage-Butterbaugh, through `RokickiConstant.External.shiuHypothesis`. It is not part of the
project's v4.36.0 build.

Fix a modulus `q ≥ 1`, a base `b ≥ 2`, and let `r₀ < r₁ < ⋯` be the primes coprime to `q`.

* For every subfield `K = ℚ + ℚθ` of `ℂ` with `θ` not real, the numbers
  `Z χ = ∑ₙ χ(rₙ) / b ^ (n + 1)` of the distinct `K`-valued Dirichlet characters `χ` modulo `q`
  are linearly independent over `K`. The principal character gives `1 / (b - 1)`, and every other
  value lies outside `K`. A weighted sum `∑ₙ w(rₙ) / b ^ (n + 1)` with `K`-valued weights `w` on
  the units lies in `K` exactly when `w` is constant. The instances `K = ℚ(i)` and `K = ℚ(√-3)`
  are stated separately.
* For every field `K`, the formal series `∑ₙ χ(rₙ) X ^ (n + 1)` of the distinct `K`-valued
  Dirichlet characters modulo `q` are linearly independent over `K(X)`.

## Main statements

* `RokickiConstant.External.linearIndependent_tsum_dirichletCharacter`
* `RokickiConstant.External.exists_tsum_eq_coe_iff`
* `RokickiConstant.External.not_exists_tsum_dirichletCharacter_eq_coe`
* `RokickiConstant.External.linearIndependent_tsum_dirichletCharacter_gaussian`
* `RokickiConstant.External.not_exists_tsum_dirichletCharacter_eq_coe_gaussian`
* `RokickiConstant.External.linearIndependent_tsum_dirichletCharacter_sqrt_neg_three`
* `RokickiConstant.External.not_exists_tsum_dirichletCharacter_eq_coe_sqrt_neg_three`
* `RokickiConstant.External.linearIndependent_characterSeries_ratFunc`
-/

open Complex PowerSeries
open scoped RatFunc LaurentSeries

namespace RokickiConstant.External

variable {q : ℕ} [NeZero q] {b : ℕ}

/-- The full family of unit-class constants modulo `q` in base `b ≥ 2` is linearly independent
over `ℚ`. -/
theorem linearIndependent_rat_unitClassConstant (hb : 2 ≤ b) :
    LinearIndependent ℚ (Real.unitClassConstant q b) :=
  (shiuHypothesis (Nat.pos_of_neZero q)).linearIndependent_rat_unitClassConstant hb

/-- For every subfield `K = ℚ + ℚθ` of `ℂ` with `θ` not real, the values
`∑ₙ χ(rₙ) / b ^ (n + 1)` of the distinct `K`-valued Dirichlet characters modulo `q` are linearly
independent over `K`. -/
theorem linearIndependent_tsum_dirichletCharacter (hb : 2 ≤ b) (K : Subfield ℂ) {θ : ℂ}
    (hθ : θ.im ≠ 0) (hK : ∀ z ∈ K, ∃ x y : ℚ, z = x + y * θ) :
    LinearIndependent K fun χ : DirichletCharacter K q ↦
      ∑' n : ℕ, ((χ (coprimePrime q n) : K) : ℂ) / b ^ (n + 1) :=
  (shiuHypothesis (Nat.pos_of_neZero q)).linearIndependent_tsum_dirichletCharacter K hb hθ hK

/-- For every subfield `K = ℚ + ℚθ` of `ℂ` with `θ` not real and all `K`-valued weights `w` on
the units modulo `q`, `∑ₙ w(rₙ) / b ^ (n + 1)` lies in `K` if and only if `w` is constant. -/
theorem exists_tsum_eq_coe_iff (hb : 2 ≤ b) (K : Subfield ℂ) {θ : ℂ} (hθ : θ.im ≠ 0)
    (hK : ∀ z ∈ K, ∃ x y : ℚ, z = x + y * θ) (w : (ZMod q)ˣ → K) :
    (∃ z : K, ∑' n : ℕ, (w (coprimePrimeUnit q n) : ℂ) / b ^ (n + 1) = z) ↔
      ∀ u v, w u = w v :=
  (shiuHypothesis (Nat.pos_of_neZero q)).exists_tsum_eq_coe_iff K hb hθ hK w

/-- For every subfield `K = ℚ + ℚθ` of `ℂ` with `θ` not real, the value `∑ₙ χ(rₙ) / b ^ (n + 1)`
of a nonprincipal `K`-valued Dirichlet character modulo `q` does not lie in `K`. -/
theorem not_exists_tsum_dirichletCharacter_eq_coe (hb : 2 ≤ b) (K : Subfield ℂ) {θ : ℂ}
    (hθ : θ.im ≠ 0) (hK : ∀ z ∈ K, ∃ x y : ℚ, z = x + y * θ) {χ : DirichletCharacter K q}
    (hχ : χ ≠ 1) :
    ¬ ∃ z : K, ∑' n : ℕ, ((χ (coprimePrime q n) : K) : ℂ) / b ^ (n + 1) = z :=
  (shiuHypothesis (Nat.pos_of_neZero q)).not_exists_tsum_dirichletCharacter_eq_coe K hb hθ hK hχ

/-- The values `∑ₙ χ(rₙ) / b ^ (n + 1)` of the distinct Dirichlet characters modulo `q` with
values in `ℚ(i)` are linearly independent over `ℚ(i)`. -/
theorem linearIndependent_tsum_dirichletCharacter_gaussian (hb : 2 ≤ b) :
    LinearIndependent (Subfield.closure {I}) fun χ : DirichletCharacter (Subfield.closure {I}) q ↦
      ∑' n : ℕ, ((χ (coprimePrime q n) : Subfield.closure {I}) : ℂ) / b ^ (n + 1) :=
  (shiuHypothesis (Nat.pos_of_neZero q)).linearIndependent_tsum_dirichletCharacter_gaussian hb

/-- The value `∑ₙ χ(rₙ) / b ^ (n + 1)` of a nonprincipal Dirichlet character modulo `q` with
values in `ℚ(i)` does not lie in `ℚ(i)`. -/
theorem not_exists_tsum_dirichletCharacter_eq_coe_gaussian (hb : 2 ≤ b)
    {χ : DirichletCharacter (Subfield.closure {I}) q} (hχ : χ ≠ 1) :
    ¬ ∃ z : Subfield.closure {I},
      ∑' n : ℕ, ((χ (coprimePrime q n) : Subfield.closure {I}) : ℂ) / b ^ (n + 1) = z :=
  (shiuHypothesis (Nat.pos_of_neZero q)).not_exists_tsum_dirichletCharacter_eq_coe_gaussian hb hχ

/-- The values `∑ₙ χ(rₙ) / b ^ (n + 1)` of the distinct Dirichlet characters modulo `q` with
values in `ℚ(√-3)` are linearly independent over `ℚ(√-3)`. -/
theorem linearIndependent_tsum_dirichletCharacter_sqrt_neg_three (hb : 2 ≤ b) :
    LinearIndependent (Subfield.closure {(√3 : ℂ) * I})
      fun χ : DirichletCharacter (Subfield.closure {(√3 : ℂ) * I}) q ↦
        ∑' n : ℕ, ((χ (coprimePrime q n) : Subfield.closure {(√3 : ℂ) * I}) : ℂ) / b ^ (n + 1) :=
  (shiuHypothesis (Nat.pos_of_neZero q)).linearIndependent_tsum_dirichletCharacter_sqrt_neg_three
    hb

/-- The value `∑ₙ χ(rₙ) / b ^ (n + 1)` of a nonprincipal Dirichlet character modulo `q` with
values in `ℚ(√-3)` does not lie in `ℚ(√-3)`. -/
theorem not_exists_tsum_dirichletCharacter_eq_coe_sqrt_neg_three (hb : 2 ≤ b)
    {χ : DirichletCharacter (Subfield.closure {(√3 : ℂ) * I}) q} (hχ : χ ≠ 1) :
    ¬ ∃ z : Subfield.closure {(√3 : ℂ) * I},
      ∑' n : ℕ, ((χ (coprimePrime q n) : Subfield.closure {(√3 : ℂ) * I}) : ℂ) / b ^ (n + 1) =
        z :=
  (shiuHypothesis (Nat.pos_of_neZero q)).not_exists_tsum_dirichletCharacter_eq_coe_sqrt_neg_three
    hb hχ

/-- For every field `K`, the series `∑ₙ χ(rₙ) X ^ (n + 1)` of the distinct `K`-valued Dirichlet
characters modulo `q` are linearly independent over `K(X)`. -/
theorem linearIndependent_characterSeries_ratFunc (K : Type*) [Field K] :
    LinearIndependent (RatFunc K) fun χ : DirichletCharacter K q ↦
      ((X * mk fun n ↦ χ (coprimePrime q n) : K⟦X⟧) : K⸨X⸩) :=
  (shiuHypothesis (Nat.pos_of_neZero q)).linearIndependent_characterSeries_ratFunc K

end RokickiConstant.External

#print axioms RokickiConstant.External.linearIndependent_rat_unitClassConstant
#print axioms RokickiConstant.External.linearIndependent_tsum_dirichletCharacter
#print axioms RokickiConstant.External.exists_tsum_eq_coe_iff
#print axioms RokickiConstant.External.not_exists_tsum_dirichletCharacter_eq_coe
#print axioms RokickiConstant.External.linearIndependent_tsum_dirichletCharacter_gaussian
#print axioms RokickiConstant.External.not_exists_tsum_dirichletCharacter_eq_coe_gaussian
#print axioms RokickiConstant.External.linearIndependent_tsum_dirichletCharacter_sqrt_neg_three
#print axioms RokickiConstant.External.not_exists_tsum_dirichletCharacter_eq_coe_sqrt_neg_three
#print axioms RokickiConstant.External.linearIndependent_characterSeries_ratFunc
