/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeCountThresholdTargets

/-! # Recovering finite prime-count prefixes from the omitted bit planes -/

open Filter Finset
namespace RokickiConstant.ErdosPrimeSeries

/-- Prime count at the (m+1)-st positive multiple of the bit modulus. -/
def thresholdIndex (k m : ℕ) : ℕ := ((m + 1) * 2 ^ k).primeCounting

/-- After removing the retained bit planes, truncate the normalized value just beyond
the last indicated threshold. Its finite binary prefix has ones at the prime counts. -/
def ThresholdPrefixDecoding : Prop := ∀ h : ℕ, ∀ᶠ k : ℕ in atTop,
  StrictMonoOn (thresholdIndex k) (Set.Iic h) ∧
  ⌊(2 : ℝ) ^ thresholdIndex k h * ((primeSeries - bitSection k) / 2 ^ k)⌋ =
    ∑ j ∈ range (h + 1), (2 : ℤ) ^ (thresholdIndex k h - thresholdIndex k j)

end RokickiConstant.ErdosPrimeSeries
