/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridFailure
import research.GapModInterval

/-! # Irrationality criteria and attainment at moving powers -/

open Filter Real
namespace RokickiConstant.GapModel.MovingMod
open ErdosPrimeSeries

/-- A positive fraction of compliant edits along a subsequence would suffice
at the minimal rate. This does not assume compliance at every position. -/
def positiveShareLaw : Prop :=
  (∃ (x : ℕ → ℕ) (u : ℚ) (θ δ : ℝ), HasSum (term x) (u:ℝ) ∧ logarithmicRaises x ∧
    (∀ t : ℝ, log 2 < t → ∀ᶠ n in atTop, (edits x primes n:ℝ)*log (log n) ≤ t*n) ∧
    0 < θ ∧ 0 < δ ∧ ∃ᶠ n in atTop,
      (failures x n (depthAt θ n):ℝ) ≤ (1-δ)*edits x primes n) → Irrational primeSeries

/-- Every fixed modulus is eventually respected, but the failure ratio tends
to one at every positive power of the logarithm for the very same sequence. -/
def wheelFailureLaw : Prop :=
  ∀ M N : ℕ, 0 < M → ∃ a b : ℝ, 0 < a ∧ a < b ∧
    (∃ r : ℚ, (r:ℝ) ∈ Set.Ioo a b ∧ ¬dyadic (r:ℝ)) ∧
    ∀ r : ℚ, (r:ℝ) ∈ Set.Icc a b → ¬dyadic (r:ℝ) → ∃ x : ℕ → ℕ,
      wheelOutput (4*M) (N+1) x (primeSeries+r) ∧ reading x = Real.rokickiConstant ∧
      exactRate x ∧ ∀ θ : ℝ, 0 < θ →
        Tendsto (fun n ↦ (failures x n (depthAt θ n):ℝ)/edits x primes n) atTop (nhds 1)

/-- The extra factor four keeps the full reading. -/
noncomputable def powerGrid (θ : ℝ) (i : ℕ) := 4*2^depthAt θ i

/-- The remaining hypothesis on primes concerns spans of consecutive primes. -/
def powerExactLaw : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → room (powerGrid θ) →
    ∀ N : ℕ, ∃ a b : ℝ, 0 < a ∧ a < b ∧
      (∃ r : ℚ, (r:ℝ) ∈ Set.Ioo a b ∧ ¬dyadic (r:ℝ)) ∧
      ∀ r : ℚ, (r:ℝ) ∈ Set.Icc a b → ¬dyadic (r:ℝ) → ∃ x : ℕ → ℕ,
        output (powerGrid θ) N (log 2/(1-θ)) x (primeSeries+r) ∧
        reading x = Real.rokickiConstant ∧
        Tendsto (fun n : ℕ ↦ (edits x primes n:ℝ)*log (log n)/n) atTop
          (nhds (log 2/(1-θ)))

end RokickiConstant.GapModel.MovingMod
