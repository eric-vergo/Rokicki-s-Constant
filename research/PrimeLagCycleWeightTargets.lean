/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagCycleTargets

/-! # Weighted two-lag estimates for independent choices of the two digits -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Cycle

noncomputable def prefixCount (N d a : ℕ) : ℕ :=
  #{i ∈ range (N-d) | rokickiDigit i = a ∧ rokickiDigit (i+d) = a}

noncomputable def weight (f : ℕ → ℕ → ℕ → ℕ) (n d e a b : ℕ) : ℝ :=
  (e:ℝ) * f n d a + (d:ℝ) * f n e b

def weighted (f : ℕ → ℕ → ℕ → ℕ) (c : ℝ) : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ d e : ℕ, 0 < d → 0 < e → (d:ℝ) ≤ (log n)^A → (e:ℝ) ≤ (log n)^A →
    opposite d e → ∀ a b : ℕ, a ≤ 1 → b ≤ 1 →
      c * Nat.gcd d e * n ≤ weight f n d e a b

/-- Exact equality for one periodic binary stream with a single defect on each three-cycle. -/
def alternatingLaw : Prop :=
  ∀ b n : ℕ, 2 * hits (fun i ↦ i % 2) b n 1 + hits (fun i ↦ i % 2) b n 2 = n-2

end RokickiConstant.MarkedMoments.Lag.Cycle
