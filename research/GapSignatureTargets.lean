/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapMovingPhaseTargets
import research.GapPairTargets

/-! # Conditional collisions and ranks using only preceding gap signatures -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

/-- Read L gaps ending at the prime of index i. Applications have L ≤ i. -/
noncomputable def pastLabel (L i : ℕ) := signature (i-L) L

/-- Two independent indices drawn uniformly with replacement conditional on phase.
The phases are weighted by their empirical proportions in the terminal shell. -/
noncomputable def pastCollision (N L : ℕ) : ℝ :=
  let t := collisionPeriod N
  (∑ r ∈ range t, classCollision ((Ico N (2*N)).filter fun i ↦ i%t = r)
    (pastLabel L)) / N

/-- Under rationality one terminal integer determines every permissible past
signature within each phase. -/
def pastLabelLawAt (t : ℕ → ℕ) : Prop :=
  ¬Irrational primeSeries → ∀ᶠ N : ℕ in atTop, ∀ L, 2*L ≤ N →
    ∀ i ≥ N, ∀ j ≥ N, i % t N = j % t N →
      ⌊gapTail i⌋₊/2 = ⌊gapTail j⌋₊/2 → pastLabel L i = pastLabel L j

def pastLabelLaw := pastLabelLawAt collisionPeriod

/-- The length can be selected after observing the prime data. -/
def pastCollisionInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop, ∃ L, 2*L ≤ N ∧
    log N * pastCollision N L ≤ 8/9 + ε

def pastCollisionCriterion : Prop := pastCollisionInput → Irrational primeSeries

/-- Zero-based ranks can be assigned separately within each phase. Equal
ranks must decode to equal labels. Splitting a label never improves cost. -/
def signatureCode (N L t : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i ∈ Ico N (2*N), ∀ j ∈ Ico N (2*N), i % t = j % t →
    f i = f j → pastLabel L i = pastLabel L j

def pastCode (N L : ℕ) := signatureCode N L (collisionPeriod N)

/-- Strict saving on average rank from the quadratic bound near zero. -/
def pastRankGapAt (t : ℕ → ℕ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ (¬Irrational primeSeries → ∀ᶠ N : ℕ in atTop, ∀ L, 2*L ≤ N →
    ∃ f, signatureCode N L (t N) f ∧ (∑ i ∈ Ico N (2*N), (f i : ℝ)) ≤ (1/2-η)*(N*log N))

def pastRankGap := pastRankGapAt collisionPeriod

/-- A lower bound on the cheapest ranks along a subsequence suffices. -/
def pastRankInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop, ∃ L, 2*L ≤ N ∧
    ∀ f, pastCode N L f → (1/2-ε)*(N*log N) ≤ ∑ i ∈ Ico N (2*N), (f i : ℝ)

def pastRankCriterion : Prop := pastRankInput → Irrational primeSeries

end RokickiConstant.GapCarry
