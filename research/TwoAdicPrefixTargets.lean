/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.Decoding
import RokickiConstantPNT.DigitDensity
import Mathlib.Algebra.Order.Ring.IsNonarchimedean

/-! # Clearing powers of two in the original prime prefixes -/

open Filter Real

namespace RokickiConstant

/-- One past the last one in a nonempty prime prefix. The first bit is one. -/
noncomputable def lastOneEnd (N : ℕ) : ℕ :=
  Nat.findGreatest (fun j ↦ rokickiDigit j = 1) (N - 1) + 1

/-- At every normalized absolute value above two and every fixed local value,
the cleared prefix error has strictly fewer than εN bits of precision eventually. -/
def twoAdicPrefixLaw (K : Type*) [Field K] (v : AbsoluteValue K ℝ) : Prop :=
  ∀ (x : K) (ε : ℝ), 0 < ε → ∀ᶠ N : ℕ in atTop,
    ((1 / 2 : ℝ) ^ (ε * N)) < v ((oeisA362583 N : K) - 2 ^ N * x)

end RokickiConstant
