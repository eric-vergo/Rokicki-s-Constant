/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapCarry

/-! # A mean residue test on all-prime packets -/

open Finset Filter Topology Real
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

/-- Least strictly positive representative of minus b times a packet.
If the residue vanishes this returns the whole modulus, including at L = 0. -/
noncomputable def carryResidue (b n L : ℕ) : ℕ := 2^L - b * blockNumerator n L % 2^L

/-- Sum over all starts from N through 2N - 1. The prime of index zero is 2. -/
noncomputable def residueSum (b N L : ℕ) : ℝ :=
  ∑ n ∈ Ico N (2*N), (carryResidue b n L : ℝ)

/-- A rational candidate must pass this exact inequality at every depth. -/
def meanCarryLaw : Prop :=
  ∀ q : ℚ, (q : ℝ) = primeSeries → ∀ N L : ℕ,
    residueSum q.den N L ≤ q.den * (primeTail (2*N+L) - primeTail (N+L))

/-- The one-sided mean test needs only a fixed proportional excess above
the natural scale along arbitrarily late shells for each proposed denominator. -/
def meanCarryCriterion : Prop :=
  (∀ b : ℕ, 0 < b → ∃ (L : ℕ → ℕ) (δ : ℝ), 0 < δ ∧
    Tendsto (fun N ↦ (L N : ℝ) / N) atTop (𝓝 0) ∧
    ∃ᶠ N : ℕ in atTop, (1+δ)*b*N*log N < residueSum b N (L N)) →
      Irrational primeSeries

end RokickiConstant.GapCarry
