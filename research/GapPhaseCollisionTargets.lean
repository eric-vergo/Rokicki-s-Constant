/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapEntropyPhaseTargets

/-! # A phase-conditioned collision criterion with the endpoint included -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

/-- Sum of squared bin counts divided by the class size. An empty class gives zero. -/
noncomputable def classCollision (I : Finset ℕ) (Y : ℕ → ℕ) : ℝ :=
  (∑ j ∈ I.image Y, ((I.filter fun i ↦ Y i = j).card:ℝ)^2) / I.card

/-- Draw the first index uniformly, and the second uniformly from the same
residue class, allowing replacement. Count equality of the integer tails. -/
noncomputable def phaseCollision (N t : ℕ) : ℝ :=
  (∑ r ∈ range t, classCollision ((Ico N (2*N)).filter fun i ↦ i%t = r)
    (fun i ↦ ⌊gapTail i⌋₊)) / N

/-- The unshifted triangular weight requires only the first moment and phase parity. -/
def phaseCollisionFinite : Prop :=
  ∀ N t : ℕ, 0 < N → 0 < t → ∀ x : ℝ, 0 < x →
    (∀ i ≥ N, ∀ j ≥ N, i%t = j%t → ⌊gapTail i⌋₊%2 = ⌊gapTail j⌋₊%2) →
    16*x*N - 8*(∑ i ∈ Ico N (2*N), gapTail i) - 16*N ≤
      9*x^2*N*phaseCollision N t

/-- A shift away from zero converts the quadratic small-tail bound into a strict gain. -/
def phaseCollisionGap : Prop :=
  ∃ η : ℝ, 0 < η ∧ (¬Irrational primeSeries → ∃ t : ℕ, 0 < t ∧
    ∀ᶠ N : ℕ in atTop, 8/9 + η ≤ log N * phaseCollision N t)

/-- No convergence hypothesis is needed. The subsequence may depend on both t and ε. -/
def phaseCollisionCriterion : Prop :=
  (∀ t : ℕ, 0 < t → ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
    log N * phaseCollision N t ≤ 8/9 + ε) → Irrational primeSeries

end RokickiConstant.GapCarry
