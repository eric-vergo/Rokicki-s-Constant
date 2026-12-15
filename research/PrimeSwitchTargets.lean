/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeTemplateTargets

/-! # Both directed unequal pairs at every short lag in the original prime digits -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch
open Template

/-- Entire pairs in [b,b+n), with first digit a and second digit 1-a. -/
noncomputable def directed (b n d a : ℕ) : ℕ :=
  #{i ∈ Ico b (b+n-d) | rokickiDigit i = a ∧ rokickiDigit (i+d) = 1-a}

def shellLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (log n)^A → ∀ a : ℕ, a ≤ 1 →
      exp (c * sqrt (log n)) ≤ (directed n n d a : ℝ)

def prefixLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (log n)^A → ∀ a : ℕ, a ≤ 1 →
      exp (c * sqrt (log n)) ≤ (directed 0 n d a : ℝ)

noncomputable def lead (k : ℕ) := ∑ i ∈ range k, raceSign i

/-- Finite transfer from one directed switch count to an interval discrepancy budget. -/
def transferLaw : Prop :=
  ∀ n d : ℕ, 0 < d → d ≤ n → ∀ a : ℕ, a ≤ 1 →
    ∀ E : ℝ, 0 ≤ E → (∀ i ≤ 3*n, |lead i| ≤ E) →
    ∃ f, budget n d 0 f ∧
      ∑ i ∈ Ico n (2*n), f i ≤ 2*E*(1 + 2*(directed n n d a : ℝ) + 3*d)

end RokickiConstant.MarkedMoments.Lag.Switch
