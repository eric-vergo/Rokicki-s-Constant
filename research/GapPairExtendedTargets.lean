/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPairLongTargets

/-! # Finite and asymptotic statements on long prime pair words -/

open Filter Finset Real Topology
namespace RokickiConstant.GapCarry

/-- Uniform over at least half of the starting indices. The last observed
prime may lie beyond the shell. The displayed data suffice at a single N. -/
def pairFiniteLaw : Prop :=
  ∀ N : ℕ, 1 < N → 200 ≤ log (log N) → (allPrime (3*N):ℝ) ≤ 6*N*log N →
  ∀ L : ℝ, log (log N) ≤ L → ∀ k : ℕ, 0 < k → (k:ℝ) ≤ L^2 →
    ∀ I ⊆ Ico N (2*N), N ≤ 2*I.card →
      I.card * (k * (log (log N) - 38*log L)) ≤ sampleCost I (pairWord k)

/-- Full pair shells in the exact population used in the irrationality test. -/
def pairExtendedLaw : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ L : ℝ, log (log N) ≤ L → ∀ k : ℕ, 0 < k → (k:ℝ) ≤ L^2 →
    k * (log (log N) - 38*log L) ≤ pairEntropy N k

/-- The number of pairs may grow as any subpower of log N. -/
def pairSubpowerLaw : Prop :=
  ∀ k : ℕ → ℕ, (∀ᶠ N : ℕ in atTop, 0 < k N) →
    Tendsto (fun N ↦ log (k N)/log (log N)) atTop (𝓝 0) →
    Tendsto (fun N ↦ pairEntropy N (k N)/(k N*log (log N))) atTop (𝓝 1)

/-- A positive proportion of the leading term even for small fixed powers.
The retained starts number at least half of the shell. -/
def pairPowerLaw : Prop :=
  ∀ α : ℝ, 0 < α → α < 1/19 → ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 0 < k →
    (k:ℝ) ≤ (log N)^α →
      4*k ≤ N ∧ k*((1-19*α)*log (log N)) ≤ pairEntropy N k

end RokickiConstant.GapCarry
