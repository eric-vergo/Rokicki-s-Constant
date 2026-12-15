/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftFilterTargets
import research.GapLiftSwitchTargets
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Separating lifted full sums from all the original prime readings -/

namespace RokickiConstant.GapModel
open ErdosPrimeSeries

/-- All prime residue readings at all integer bases at least two.
The all-index weights are arbitrary rational-valued functions on ℕ. -/
noncomputable def residueSources : Set ℝ :=
  ⋃ (m : ℕ) (b : ℕ), Set.range (allReading primes (m+1) (b+2)) ∪
    Set.range (Real.weightedResidueConstant (m+1) (b+2))

/-- Full prime sums at every base, ρ, all residue readings, and optional
extra parameters T. No algebraic hypothesis on these numbers is needed. -/
noncomputable def sourceField (T : Set ℝ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ
    (insert primeSeries (insert Real.rokickiConstant (T ∪ Set.range (higherSum primes) ∪
      residueSources)))

def containsReadings (K : IntermediateField ℚ ℝ) (x : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) [NeZero m] (b : ℕ), 2 ≤ b →
    (∀ w, allReading x m b w ∈ K) ∧ (∀ w, filteredReading x m b w ∈ K)

def sourceFieldLaw : Prop :=
  ∀ T : Set ℝ, T.Countable → Countable (sourceField T) ∧
    ∀ {M N : ℕ} {x : ℕ → ℕ} {y : ℝ}, wheelOutput M N x y →
      containsReadings (sourceField T) x

/-- The rational witness can depend on the countable set of extra parameters.
The rational total is chosen before that set. -/
def separatedLaw : Prop :=
  ∀ M N : ℕ, 0 < M → ∃ q : ℚ, primeSeries < q ∧ ¬dyadic (q-primeSeries) ∧
    ∀ T : Set ℝ, T.Countable → ∃ x : ℕ → ℕ,
      wheelOutput M (N+1) x q ∧ (∀ i, x i ≡ primes i [MOD 4]) ∧
      reading x = Real.rokickiConstant ∧ containsReadings (sourceField T) x ∧
      AlgebraicIndependent (sourceField T).toSubfield (higherSum x)

end RokickiConstant.GapModel
