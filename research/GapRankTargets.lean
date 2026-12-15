/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapSignatureTargets
import research.GapPacketCollisionTargets

/-! # A single rank statistic using a short packet and a slower period -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open ErdosPrimeSeries

/-- This factorial uses three iterated binary logarithms. -/
def rankPeriod (N : ℕ) := collisionPeriod (Nat.log 2 N)

/-- The modulus is twice the least power of two above the binary logarithm. -/
def rankDepth (N : ℕ) := precisionBits N + 1

def shortCode (N : ℕ) := signatureCode N (rankDepth N) (rankPeriod N)

/-- A lower bound at the endpoint suffices. -/
def shortRankCriterion : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop, ∀ f, shortCode N f →
    (1/2-ε)*(N*log N) ≤ ∑ i ∈ Ico N (2*N), (f i : ℝ)) → Irrational primeSeries

/-- The prime tuple upper bound supplies all exponents below one. -/
def shortRankLower : Prop :=
  ∀ s : ℝ, s < 1 → ∀ᶠ N : ℕ in atTop, ∀ f, shortCode N f →
    N * (log N)^s ≤ ∑ i ∈ Ico N (2*N), (f i : ℝ)

end RokickiConstant.GapCarry
