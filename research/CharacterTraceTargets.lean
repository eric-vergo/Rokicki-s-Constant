/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CharacterCoordinateTargets
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Trace.Basic

/-! # Rational traces of actual complex character values on the native prime sequence -/

namespace RokickiConstant

variable {K ι : Type*} [Field K] [CharZero K] {q : ℕ} [NeZero q]

/-- A real prime reading whose digit at u is the rational field trace of βχ(u). -/
noncomputable def characterTraceReading (β : K) (ψ : DirichletCharacter K q) (b : ℕ) : ℝ :=
  Real.weightedResidueConstant q b fun u ↦ Algebra.trace ℚ K (β * ψ u)

/-- One and the trace readings indexed by a rational basis. -/
noncomputable def characterTracesWithOne (e : Module.Basis ι ℚ K)
    (ψ : DirichletCharacter K q) (b : ℕ) (j : Option ι) : ℝ :=
  j.elim 1 fun i ↦ characterTraceReading (e i) ψ b

/-- The value of the actual complex prime series of a character at 1/b. -/
noncomputable def complexCharacterReading (χ : DirichletCharacter ℂ q) (b : ℕ) : ℂ :=
  ∑' n : ℕ, χ (coprimePrimeUnit q n) / (b:ℂ)^(n+1)

/-- The automorphism taking a primitive hth root to its tth power. -/
noncomputable def characterTraceAutomorphism (K : Type*) [Field K] [CharZero K] (h : ℕ)
    [NeZero h] [IsCyclotomicExtension {h} ℚ K] (t : (ZMod h)ˣ) : K ≃ₐ[ℚ] K :=
  (IsCyclotomicExtension.autEquivPow K (Polynomial.cyclotomic.irreducible_rat (NeZero.pos h))).symm t

/-- Embed the finite cyclotomic coefficients before summing the different numerical readings. -/
noncomputable def characterWeightedPowers (h : ℕ) [NeZero h] [IsCyclotomicExtension {h} ℚ K]
    (ιK : K →ₐ[ℚ] ℂ) (β : K) (χ : DirichletCharacter ℂ q) (b : ℕ) : ℂ :=
  ∑ t : (ZMod h)ˣ, ιK (characterTraceAutomorphism K h t β) *
    complexCharacterReading (χ ^ (t : ZMod h).val) b

end RokickiConstant
