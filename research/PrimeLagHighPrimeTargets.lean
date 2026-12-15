/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagEvenTargets
import research.PrimeLagBandShiftTargets

/-! # Prime approximations with logarithmic savings at a fixed even moment order -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band.High

def levelLaw (r : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, 2 ≤ level r n ∧ (level r n ^ 42)^(2*r) ≤ cutoff n ∧
    (1/(504*(r:ℝ)))*log n ≤ log (level r n) ∧ log (level r n) ≤ log n

def rate (r k : ℕ) : Prop :=
  ∀ A j : ℕ, ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, (H:ℝ) ≤ (log n)^A →
    ∀ a : Fin k → ℕ, (∀ i, a i ≤ H) → ∀ right : Bool,
      let Y := oddPrime n
      let Z := oddPrime (2*n)
      (log n)^j * |(∑ p ∈ intervalPrimes Y Z, ∏ i, clipped (level r n) Y Z (offset right p (a i))) -
        n * anchorMean (level r n) a| ≤ n

noncomputable def side (r n H : ℕ) (right : Bool) (p : ℕ) :=
  ∑ a ∈ Ioc 0 H, turnRe a * clipped (level r n) (oddPrime n) (oddPrime (2*n)) (offset right p a)

def sideLaw (r : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, (H:ℝ) ≤ (log n)^A →
    ∀ right : Bool,
      ∑ p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n)), side r n H right p ^ (2*r) ≤
        C * n * (log n)^r * (H + log n)^r

def windowLaw (r : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, (H:ℝ) ≤ (log n)^A →
    weightedEven r n H (windowTest n H (level r n) 20) * (log n)^r ≤
      C * H * n * (H + log n)^r

noncomputable def sample (r n i : ℕ) :=
  scale n * clipped (level r n) (oddPrime n) (oddPrime (2*n)) i

def shiftRate (r : ℕ) (P : ℕ → ℕ → ℝ) : Prop :=
  ∀ A j : ℕ, ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, (h:ℝ) ≤ (log n)^A →
    |symShift (oddPrime (2*n)) (P n) (sample r n) h - scale n * n * corr (level r n) h| ≤
      n / (log n)^j

def projectionLaw (r : ℕ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, 0 < H →
    (H:ℝ) ≤ (log n)^A → κ * H * n ≤ projection n H (windowTest n H (level r n) 20)

end RokickiConstant.MarkedMoments.Lag.Band.High
