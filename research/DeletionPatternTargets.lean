/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionExact

/-! # Relations of finite tuples of arbitrary mask differences -/

open Filter MvPolynomial
namespace RokickiConstant.SparseDeletion

variable {ι : Type} [Fintype ι]

open Classical in
/-- The vector of retained bits at a chosen pair. -/
noncomputable def pattern (a : ι → ℕ → Prop) (k : ℕ) : ι → Bool :=
  fun i ↦ decide (a i k)

/-- Vectors occurring at arbitrarily late pairs. -/
def recurrent (a : ι → ℕ → Prop) (v : ι → Bool) : Prop :=
  ∃ᶠ k in atTop, pattern a k = v

open Classical in
/-- Independent indeterminates for the recurrent bit vectors, plus the transient offset. -/
noncomputable def patternForm (a : ι → ℕ → Prop) (r : ι → ℚ) (i : ι) :
    MvPolynomial {v // recurrent a v} ℚ :=
  C (r i) + ∑ v : {v // recurrent a v}, if v.val i then X v else 0

/-- All polynomial relations are detected by formal affine substitution.
The constants are dyadic and come from a finite initial segment. -/
def patternLaw : Prop :=
  ∀ {ι : Type} [Fintype ι] (a : ι → ℕ → Prop), ∃ (r : ι → ℚ) (N : ℕ),
    (∀ i, ∃ z : ℤ, 2^N * r i = z) ∧
    ∀ P : MvPolynomial ι ℚ, aeval (maskDiff ∘ a) P = 0 ↔ aeval (patternForm a r) P = 0

end RokickiConstant.SparseDeletion
