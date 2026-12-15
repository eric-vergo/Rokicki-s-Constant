/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighWidthTargets
import research.PrimeLagEvenTransferTargets

/-! # The exact linear lag target and a test for signed tails -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments

def primeLagLinearLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (log n)^A →
      ∀ a : ℕ, a ≤ 1 → c * n ≤ (d:ℝ) * lagCount n d a

def fixedLagLinearLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 0 < d → ∀ᶠ N : ℕ in atTop,
    ∀ a : ℕ, a ≤ 1 → c * N ≤ (d:ℝ) *
      (#{i ∈ range (N-d) | rokickiDigit i = a ∧ rokickiDigit (i+d) = a} : ℝ)

namespace Lag.Band.High

noncomputable def trim (u x : ℝ) : ℝ := max (-u) (min u x)

noncomputable def residual (n H : ℕ) (T : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ x ∈ range (oddPrime (2*n) + H), shellLead n H x * (T x - trim u (T x))

def trimTransferLaw : Prop :=
  ∀ n H d : ℕ, ∀ T : ℕ → ℝ, ∀ κ K : ℝ, 0 < K → 0 < H →
    ((oddPrime (2*n):ℝ) + H) * d^2 ≤ κ * H * n / 2 →
    κ * H * n ≤ projection n H T → residual n H T (K*d) ≤ κ * H * n / 8 →
      κ * n ≤ 8 * K * d * lagMatches n d

/-- A single fixed order and one constant control every short lag. -/
def signedTailLaw : Prop :=
  ∃ r : ℕ, 2 ≤ r ∧ ∃ K : ℝ, 0 < K ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (log n)^A →
      let H := ⌈(112896:ℝ)*r*d^2*log n⌉₊
      let T := windowTest n H (level r n) 20
      residual n H T (K*d) ≤ ((1/(504*(r:ℝ)))/16) * H * n / 8

/-- The scalar window inequalities alone permit rare high pulses.
The constant occupancy is twice the square of the lag. -/
def scalarBarrier : Prop :=
  ∀ c : ℝ, 0 < c → ∀ R d₀ : ℕ, ∃ d : ℕ, d₀ ≤ d ∧ 0 < d ∧
    ∃ s : Finset ℕ, s.Nonempty ∧ ∃ D F T : ℕ → ℝ,
      (∀ x ∈ s, 0 ≤ F x ∧ F x ≤ 2*d^2 ∧ |D x| ≤ 2*d^2 ∧ |D x| ≤ d + F x) ∧
      3 * (s.card:ℝ) * d^2 ≤ ∑ x ∈ s, (2 * D x * T x - T x ^ 2) ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ R →
        ∑ x ∈ s, (2*(d:ℝ)^2 * T x ^ (2*r)) ≤ 2 * (d:ℝ)^2 * s.card * (d:ℝ)^(2*r)) ∧
      ∑ x ∈ s, F x < c * s.card * d

end Lag.Band.High

end RokickiConstant.MarkedMoments
