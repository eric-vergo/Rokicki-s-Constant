/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeRemainderTargets

/-! # Exact expansion of the prime-modulus mixed kernel -/

open Finset
open scoped ComplexConjugate
namespace RokickiConstant.MarkedMoments

/-- The real part of the phase of the signed shift j − i. -/
noncomputable def quarterPair (i j : ℕ) : ℝ :=
  (conj (Complex.I^i) * Complex.I^j).re

/-- The congruence detects divisibility of p + j − i, allowing signed shifts. -/
noncomputable def shiftWeight (ℓ p i j : ℕ) : ℝ :=
  if (p : ZMod ℓ) = i - (j : ZMod ℓ) then -1 else 1 / ((ℓ : ℝ) - 1)

/-- Centered prime count on the common interval. -/
noncomputable def centeredCount (X Z : ℕ) (m : ℝ) : ℝ :=
  ∑ p ∈ Ico X Z with p.Prime, (1 - m * (ZMod.χ₄ p : ℝ))

/-- One modulus, including every pair of window indices, even when 2H > ℓ. -/
noncomputable def primeKernel (X Z H ℓ : ℕ) (m : ℝ) : ℝ :=
  ∑ p ∈ Ico X Z with p.Prime, (1 - m * (ZMod.χ₄ p : ℝ)) *
    ∑ i ∈ range H, ∑ j ∈ range H, quarterPair i j * shiftWeight ℓ p i j

/-- The constant part of the off-diagonal has favorable sign for H ≥ 2. -/
noncomputable def primeMain (H ℓ : ℕ) : ℝ :=
  ((ℓ : ℝ) * H - ‖∑ j ∈ range H, Complex.I^j‖^2) / ((ℓ : ℝ) - 1)^2

def primeKernelLaw : Prop :=
  ∀ X Z H ℓ : ℕ, ∀ m : ℝ, ℓ.Prime → 2 ≤ H → H ≤ ℓ → ℓ < X →
    (H : ℝ) / (ℓ - 1 : ℝ) ≤ primeMain H ℓ ∧
    (primeKernel X Z H ℓ m : ℂ) = (centeredCount X Z m : ℂ) * primeMain H ℓ -
      modulusRemainder X Z H ℓ m

end RokickiConstant.MarkedMoments
