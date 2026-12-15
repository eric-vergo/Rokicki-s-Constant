/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagMainTargets

/-! # Separated positive weights for the reduced-residue sum -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag
open PrimeTupleSelberg

noncomputable def gcdWeight (k j a n : ℕ) :=
  tripleLoss n^k * (n.gcd a:ℝ)^j / (n:ℝ)^(j+1)

noncomputable def visibleWeight (k H n : ℕ) :=
  tripleLoss n^k * visible H n / (n:ℝ)^2

/-- The diagonal has one harmonic weight and three summable factors. -/
def diagonalTermLaw : Prop :=
  ∀ t u v a : ℕ, Squarefree t → Squarefree u → Squarefree v →
    let z := u.gcd v
    |unitTerm a a 0 t u v| ≤ tripleLoss t^4 / t *
      gcdWeight 4 1 a (u/z) * gcdWeight 4 1 a (v/z) * gcdWeight 6 2 a z

/-- Cancelling a progression in b leaves two visible divisor weights. -/
def offDiagonalTermLaw : Prop :=
  ∀ t u v a H : ℕ, Squarefree t → Squarefree u → Squarefree v → 0 < a → a ≤ H →
    let z := u.gcd v
    |∑ b ∈ (Ioc 0 H).erase a, turnRe b * unitTerm a b (Nat.dist a b) t u v| ≤
      5 * visibleWeight 6 H t * gcdWeight 4 1 a (u/z) *
        visibleWeight 4 H (v/z) * gcdWeight 7 1 a z

end RokickiConstant.MarkedMoments.Lag
