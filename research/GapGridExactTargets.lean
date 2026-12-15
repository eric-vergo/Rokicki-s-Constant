/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridRate
import research.GapLiftWheel
import research.GapLiftTypical

/-! # Exact rate for increasing replacements with rational corrections -/

open Filter Real
namespace RokickiConstant.GapModel.MovingMod
open ErdosPrimeSeries

def exactRate (x : ℕ → ℕ) : Prop :=
  Tendsto (fun n : ℕ ↦ (edits x primes n:ℝ)*log (log n)/n) atTop (nhds (log 2)) ∧
  Tendsto (fun n : ℕ ↦ (nonprimeCount x n:ℝ)*log (log n)/n) atTop (nhds (log 2))

/-- The prescribed correction is rational. The total need not be.
Both the edit count and the count of composites have the same limiting rate. -/
def exactIntervalLaw : Prop :=
  ∀ M N : ℕ, 0 < M → ∃ a b : ℝ, 0 < a ∧ a < b ∧
    (∃ r : ℚ, (r:ℝ) ∈ Set.Ioo a b ∧ ¬dyadic (r:ℝ)) ∧
    ∀ r : ℚ, (r:ℝ) ∈ Set.Icc a b → ¬dyadic (r:ℝ) → ∃ x : ℕ → ℕ,
      wheelOutput (4*M) (N+1) x (primeSeries+r) ∧
      reading x = Real.rokickiConstant ∧
      (∃ᶠ i in atTop, primes i < x i ∧ x i < primes (i+1) ∧ ¬(x i).Prime) ∧
      exactRate x

end RokickiConstant.GapModel.MovingMod
