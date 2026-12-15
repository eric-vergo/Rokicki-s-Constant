/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagCycleWeightTargets

/-! # Rank doubling and an explicit threshold for incompatible bad lags -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Cycle

def small (f : ℕ → ℕ → ℕ → ℕ) (n d : ℕ) (K : ℝ) : Prop :=
  ∃ a : ℕ, a ≤ 1 ∧ (d:ℝ) * f n d a ≤ K*n

def doubleLaw (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop, ∀ d : ℕ,
    0 < d → (d:ℝ) ≤ (log n)^A →
      (∃ j ∈ ({d,2*d} : Finset ℕ), ∀ a : ℕ, a ≤ 1 → (1/6-η)*n ≤ (f n j a : ℝ)) ∧
      (∀ K : ℝ, 0 ≤ K → small f n d K →
        ∀ b : ℕ, b ≤ 1 → (1/2-η-2*K/d)*n ≤ (f n (2*d) b : ℝ))

def fifthLaw (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ K : ℝ, 0 ≤ K → K < 1/5 → ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop, ∀ d e : ℕ,
    0 < d → 0 < e → d ≤ 2*e → e ≤ 2*d → (d:ℝ) ≤ (log n)^A → (e:ℝ) ≤ (log n)^A →
    small f n d K → small f n e K → ¬ opposite d e

end RokickiConstant.MarkedMoments.Lag.Cycle
