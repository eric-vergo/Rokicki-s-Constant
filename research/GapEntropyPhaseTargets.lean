/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapEntropyTargets

/-! # The parity information required by a rational weighted prime sum -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

/-- Sum of information contents on a finite class. The empty class contributes zero. -/
noncomputable def classInformation (I : Finset ℕ) (Y : ℕ → ℕ) : ℝ :=
  ∑ i ∈ I, log ((I.card:ℝ) / (I.filter fun j ↦ Y j = Y i).card)

/-- Empirical Shannon entropy of Y conditioned on the index modulo t, in nats. -/
noncomputable def phaseEntropy (N t : ℕ) (Y : ℕ → ℕ) : ℝ :=
  (∑ r ∈ range t, classInformation ((Ico N (2*N)).filter fun i ↦ i%t = r) Y) / N

/-- With p₀=2, the parity of the integer part gives the binary digit
at one-based position i for every i starting at 2. -/
def parityDigitLaw : Prop :=
  ∀ i : ℕ, 2 ≤ i → ⌊gapTail i⌋₊ % 2 = ⌊2^i * primeSeries⌋₊ % 2

/-- Rationality forces the loss of one bit against the geometric upper bound. -/
def phaseCapLaw : Prop :=
  ¬Irrational primeSeries → ∃ t : ℕ, 0 < t ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    phaseEntropy N t (fun i ↦ ⌊gapTail i⌋₊) ≤ log (log N) + 1 - log 2 + ε

/-- It suffices to beat the conditional constant along some subsequence for each period. -/
def phaseCriterion : Prop :=
  (∀ t : ℕ, 0 < t → ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ N : ℕ in atTop,
      log (log N) + 1 - log 2 + ε < phaseEntropy N t (fun i ↦ ⌊gapTail i⌋₊)) →
    Irrational primeSeries

end RokickiConstant.GapCarry
