/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRawStrideTargets
import research.GapBlockEntropyTargets

/-! # Shannon information of untagged signature words -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open ErdosPrimeSeries

/-- Total information in nats, compared with an allowance for choosing
the retained proportion. No lower cutoff on that proportion is imposed. -/
def wordShannonInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ H : ℕ, ∃ᶠ N : ℕ in atTop,
    ∃ L d h : ℕ, 2*L ≤ N ∧ 0 < d ∧ H ≤ h ∧
      ∃ I ⊆ Ico N (2*N-d*h), I.Nonempty ∧
        ((h:ℝ)+1)*I.card*(log (N*log N/(2*I.card)) + 1 - ε) ≤
          sampleCost I (signatureWord L d h)

def wordShannonCriterion : Prop := wordShannonInput → Irrational primeSeries

/-- Comparison to the raw second-moment hypothesis at the same empirical scale. -/
def shannonOfRaw : Prop := rawStrideInput → wordShannonInput

/-- A period costs only a fixed number of nats per entire word. -/
def rationalWordCeiling : Prop :=
  ¬Irrational primeSeries → ∃ B η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop,
    ∀ L d h : ℕ, 2*L ≤ N → ∀ I ⊆ Ico N (2*N-d*h), I.Nonempty →
      sampleCost I (signatureWord L d h) ≤
        I.card * (B + ((h:ℝ)+1)*(log (N*log N/(2*I.card)) + 1 - η))

/-- A single growing excess in entropy is also sufficient. -/
def marginalShannonCriterion : Prop :=
  (∀ B : ℝ, ∃ᶠ N : ℕ in atTop, ∃ L, 2*L ≤ N ∧ ∃ I ⊆ Ico N (2*N), I.Nonempty ∧
    I.card * (B + log (N*log N/I.card)) ≤ sampleCost I (pastLabel L)) →
      Irrational primeSeries

end RokickiConstant.GapCarry
