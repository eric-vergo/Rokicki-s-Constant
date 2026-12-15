/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandTargets
import research.PrimeLagTensorTargets

/-! # Even moments and lag losses arbitrarily close to linear -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments

namespace Lag.Band

/-- Keep every lcm of at most 2r selected divisor tests below level one third. -/
noncomputable def level (r n : ℕ) := ⌊(n:ℝ)^((1:ℝ)/(252*r))⌋₊

noncomputable def weightedEven (r n H : ℕ) (T : ℕ → ℝ) : ℝ :=
  ∑ x ∈ range (oddPrime (2*n) + H), (window n H x).card * T x ^ (2*r)

/-- Both inequalities use the same integer test and physical width. -/
def evenInput (r : ℕ) : Prop :=
  ∃ B : ℕ, 0 < B ∧ ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
    ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (log n)^A →
      let H := ⌈(B:ℝ) * d^2 * log n⌉₊
      let T := windowTest n H (level r n) 20
      0 < H ∧ ((oddPrime (2*n):ℝ) + H) * d^2 ≤ κ * H * n / 2 ∧
        κ * H * n ≤ projection n H T ∧ weightedEven r n H T ≤ C * d^(2*r) * H * (n:ℝ)

end Lag.Band

def primeLagEvenLaw (r : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (log n)^A →
      ∀ a : ℕ, a ≤ 1 → c * n ≤ (d:ℝ)^((2*(r:ℝ))/(2*r-1)) * lagCount n d a

def primeLagNearLinearLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (log n)^A →
      ∀ a : ℕ, a ≤ 1 → c * n ≤ (d:ℝ)^(1+ε) * lagCount n d a

def fixedLagNearLinearLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 0 < d →
    ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, a ≤ 1 →
      c * N ≤ (d:ℝ)^(1+ε) *
        (#{i ∈ range (N-d) | rokickiDigit i = a ∧ rokickiDigit (i+d) = a} : ℝ)

end RokickiConstant.MarkedMoments
