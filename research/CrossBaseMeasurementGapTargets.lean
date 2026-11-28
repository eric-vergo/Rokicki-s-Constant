/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBiasDecodingTargets
import RokickiConstantPNT.LeastNonresiduePrediction

/-! # The measurement gap for a wrong prime-digit prefix -/

open Filter Real Topology

namespace RokickiConstant.CrossBase

/-- Competitors agree with the first S actual bits and differ at some index strictly below N.
All future binary digits are unrestricted, including constant tails. -/
def competingBits (S N : ℕ) (d : ℕ → ℕ) : Prop :=
  (∀ j, d j ≤ 1) ∧ (∀ j < S, d j = rokickiDigit j) ∧ ∃ j < N, d j ≠ rokickiDigit j

/-- Absolute measurement errors realized by competitors, at the given radix and fixed seed. -/
def competingBiasErrors (b S N : ℕ) : Set ℝ :=
  {u | ∃ d, competingBits S N d ∧ u = |streamBias b d - distinctFailureBias b|}

/-- Infimum of the realized errors of all wrong N-digit prefixes with the given seed. -/
noncomputable def measurementGap (b S N : ℕ) : ℝ := sInf (competingBiasErrors b S N)

/-- One fixed seed makes the least measurement gap asymptotic to the native optimal
prediction error times the exact radix factor. The sets are eventually nonempty. -/
def measurementGapLaw : Prop := ∀ b : ℕ, 3 ≤ b → ∃ S : ℕ,
  (∀ᶠ N : ℕ in atTop, (competingBiasErrors b S N).Nonempty ∧ 0 < measurementGap b S N) ∧
  Tendsto (fun N : ℕ ↦ measurementGap b S N / PNT.optimalError N) atTop
    (𝓝 (2*((b:ℝ)-1)/(b-2)))

end RokickiConstant.CrossBase
