/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapSparseSwitch

/-! # Binary switches versus the mean of positive packet residues -/

open Finset Filter Real
namespace RokickiConstant.GapCarry

/-- The final term charges the small terminal tails by a uniform quadratic bound. -/
def logScaleLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ b L j : ℕ, 0 < b → L ≤ N →
    (switches b N : ℝ)/4 - budget b N L ≤ residueSum b N L / 2^L ∧
    residueSum b N L / 2^L ≤ budget b N L + j*((switches b N:ℝ)+1) + N/2^j +
      C * N * (2^L / (2^j * b * log N))^2

/-- A fixed positive excess at bounded multiples of log N is equivalent to
positive upper frequency of switches in the corresponding binary orbit. -/
def logScaleEquivalence : Prop :=
  ∀ b : ℕ, 0 < b →
    ((∃ ζ : ℝ, 0 < ζ ∧ ∃ᶠ N : ℕ in atTop, ζ*N ≤ switches b N) ↔
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ L : ℕ,
      A * b * log N ≤ (2:ℝ)^L ∧ (2:ℝ)^L ≤ 2 * A * b * log N ∧
      (1+δ) * b * N * log N < residueSum b N L)

end RokickiConstant.GapCarry
