/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandRateTargets
import research.PrimeLagBandMomentTargets

/-! # Fourth moments for arbitrary short physical widths -/

open Finset Filter Real
namespace RokickiConstant.MarkedMoments.Lag.Band

/-- The one-sided sum through H, excluding the anchor, before density scaling. -/
noncomputable def rawSide (n H : ℕ) (right : Bool) (p : ℕ) :=
  ∑ a ∈ Ioc 0 H, turnRe a * clipped (depth n) (oddPrime n) (oddPrime (2*n)) (offset right p a)

def sideFourthLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, (H:ℝ) ≤ (log n)^A →
    ∀ right : Bool,
      ∑ p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n)), rawSide n H right p ^ 4 ≤
        C * n * (log n)^2 * (H + log n)^2

/-- Physical window (x-H,x] clipped to the prime shell, weighted by the number
of odd primes there. No lower cutoff on H is needed. -/
def windowFourthLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, (H:ℝ) ≤ (log n)^A →
    weightedFourth n H (windowTest n H (depth n) 20) * (log n)^2 ≤
      C * H * n * (H + log n)^2

def projectionLaw : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, 0 < H →
    (H:ℝ) ≤ (log n)^A → κ * H * n ≤ projection n H (windowTest n H (depth n) 20)

end RokickiConstant.MarkedMoments.Lag.Band
