/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandGlobalTargets
import research.PrimeLagAnchorTargets

/-! # Uniform unit anchors and actual odd primes in a physical interval -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band

/-- Uniform average over a complete period or just its units. -/
noncomputable def average (units : Bool) (P : ℕ) (f : ℕ → ℝ) :=
  (∑ u ∈ residues units P, f u) / (residues units P).card

noncomputable def anchorMean {k : ℕ} (y : ℕ) (a : Fin k → ℕ) :=
  average true (period (allPrimes y)) (fun u ↦ ∏ i, test y 20 (u+a i))

/-- The four slots share a single anchor. -/
def anchorIdentity : Prop :=
  ∀ y : ℕ, ∀ a : Fin 4 → ℕ, anchorMean y a = jointMean y id a

/-- Z is excluded. Both the anchor and all displaced test sites lie in [Y,Z). -/
noncomputable def clipped (y Y Z i : ℕ) := if i ∈ Ico Y Z then test y 20 i else 0

/-- All k displacements face the same direction. The application uses k=1 or k=4. -/
def anchorComparison : Prop :=
  ∀ k y H Q Y Z : ℕ, 2 ≤ y → (y^42)^k ≤ Q → Q < Y → H ≤ Y →
    ∀ E : ℕ → ℝ, (∀ m, 0 ≤ E m) →
    (∀ m ∈ squarefreeRange Q, primeDiscrepancy Y Z m (E m)) →
    ∀ a : Fin k → ℕ, (∀ i, a i ≤ H) → ∀ right : Bool,
      |(∑ p ∈ intervalPrimes Y Z, ∏ i, clipped y Y Z (offset right p (a i))) -
        (intervalPrimes Y Z).card * anchorMean y a| ≤
        (∏ p ∈ allPrimes y, (p:ℝ)/(p-1))^(2*k) *
          ((∑ m ∈ squarefreeRange Q, (divisorsCount m:ℝ)^k * E m) + 2 * H * (y^42:ℝ)^k)

end RokickiConstant.MarkedMoments.Lag.Band
