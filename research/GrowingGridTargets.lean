/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DyadicPrimeDeficitTargets

/-! # Quantitative odd-part growth from uniform same-residue runs -/

open Filter Real Topology

namespace RokickiConstant.Stammer

/-- A growing zero run and a growing one run start between index n and 2n−2.
The indices refer to the sequence of odd primes beginning with 3. -/
def growingRunWindowLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ L : ℕ, c * log (log n) ≤ L ∧
    ∀ b : ℕ, b ≤ 1 → ∃ s : ℕ, n+s+1 < 2*n ∧ ∀ j < L, rokickiDigit (n+s+j)=b

/-- Lower growth of the odd part on the actual continued-fraction denominators. -/
def polylogOddPartLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop,
    let D := (rokickiConstant.convergent i).den
    (log (log D)) ^ c < ordCompl[2] D

end RokickiConstant.Stammer
