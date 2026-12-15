/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagTargets

/-! # Two positive rank lags with different powers of two -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Cycle

/-- Matches inside the half-open block [b,b+n). -/
noncomputable def hits (w : ℕ → ℕ) (b n d : ℕ) : ℕ :=
  #{i ∈ Ico b (b+n-d) | w i = w (i+d)}

def opposite (d e : ℕ) : Prop :=
  let g := Nat.gcd d e
  Odd (d/g+e/g)

def finiteLaw : Prop :=
  ∀ w : ℕ → ℕ, (∀ i, w i ≤ 1) → ∀ b n d e : ℕ, 0 < d → 0 < e → opposite d e →
    let g := Nat.gcd d e
    g * (n + g - (d+e)) ≤ e * hits w b n d + d * hits w b n e

/-- The same lag gives the lower bound for both members of the alphabet. -/
def primeLaw : Prop :=
  ∀ η : ℝ, 0 < η → ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ d e : ℕ, 0 < d → 0 < e → (d:ℝ) ≤ (log n)^A → (e:ℝ) ≤ (log n)^A →
    opposite d e → ∃ j ∈ ({d,e} : Finset ℕ), ∀ a : ℕ, a ≤ 1 →
      (1/2-η) * Nat.gcd d e * n ≤ ((d:ℝ)+e) * lagCount n j a

def prefixLaw : Prop :=
  ∀ η : ℝ, 0 < η → ∀ A : ℝ, 0 ≤ A → ∀ᶠ N : ℕ in atTop,
    ∀ d e : ℕ, 0 < d → 0 < e → (d:ℝ) ≤ (log N)^A → (e:ℝ) ≤ (log N)^A →
    opposite d e → ∃ j ∈ ({d,e} : Finset ℕ), ∀ a : ℕ, a ≤ 1 →
      (1/2-η) * Nat.gcd d e * N ≤ ((d:ℝ)+e) *
        (#{i ∈ range (N-j) | rokickiDigit i = a ∧ rokickiDigit (i+j) = a} : ℝ)

end RokickiConstant.MarkedMoments.Lag.Cycle
