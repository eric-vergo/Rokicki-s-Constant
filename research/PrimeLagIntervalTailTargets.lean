/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighOffCenterTargets

/-! # An averaged signed residual on a multiplicative interval of widths -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band.High

noncomputable def sampleWidth (n m : ℕ) := ⌈(225792:ℝ)*m^2*log n⌉₊

/-- A one-sided sum of signed excesses. The summands may have either sign. -/
def averagedOffTailLaw : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ K₀ : ℝ, ∃ K : ℝ, K₀ ≤ K ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ D : ℕ, 1 ≤ D → (D:ℝ) ≤ (log n)^A →
      ∑ m ∈ Icc D (C*D), offTail n (sampleWidth n m) (K*m) ≤
        ∑ m ∈ Icc D (C*D), ((1:ℝ)/16128) * sampleWidth n m * n / 16

/-- Only one test is required, chosen after the shell and the rank lag. -/
def someOffTailLaw : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ K₀ : ℝ, ∃ K : ℝ, K₀ ≤ K ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (log n)^A → ∃ m ∈ Icc d (C*d),
      offTail n (sampleWidth n m) (K*m) ≤ ((1:ℝ)/16128) * sampleWidth n m * n / 16

def intervalTransferLaw : Prop :=
  (averagedOffTailLaw → someOffTailLaw) ∧ (someOffTailLaw → primeLagLinearLaw)

end RokickiConstant.MarkedMoments.Lag.Band.High
