/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.ZMod.Basic

/-! # A common polynomial denominator for positive radix dilations -/

open scoped Polynomial

namespace RokickiConstant

/-- A polynomial factor with nonzero constant coefficient dilates to a multiple
of itself times the given denominator at every positive dilation exponent. -/
def FiniteMahlerDenominator (p b : ℕ) (D : (ZMod p)[X]) : Prop :=
  ∃ H : (ZMod p)[X], H.coeff 0 ≠ 0 ∧
    ∀ j : ℕ, D * H ∣ Polynomial.expand (ZMod p) (b ^ (j + 1)) H

end RokickiConstant
