/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PowerGridTargets

/-! # Sharp exponent one along grids of small doubling order -/

open Filter Real Topology
namespace RokickiConstant.Stammer

/-- Absolute error at the nearest grid point, including the factor q·2ⁿ. -/
noncomputable def powerGridError (n q : ℕ) : ℝ :=
  |rokickiConstant - round (q * 2^n * rokickiConstant) / (q * 2^n)|

/-- For each tolerance a single order threshold works for all late grids,
including q = 1. No reduction is required of a/(q·2ⁿ). -/
def powerRateLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ q P : ℕ,
    0 < q → 0 < P → 2^P ≡ 1 [MOD q] →
    C * log (oddPrime n) ^ 8 * P < (oddPrime n : ℝ) ^ (1/6 : ℝ) →
    (∀ a : ℤ, 1 / ((q:ℝ) * 2^n) ^ (1+ε) < |rokickiConstant - a / (q * 2^n)|) ∧
    (1/2 : ℝ) ^ (1+ε) ≤ powerGridError n q ^ ((n:ℝ)⁻¹) ∧
    powerGridError n q ^ ((n:ℝ)⁻¹) ≤ 1/2

/-- The odd modulus may vary with the index. The little-o condition concerns
any positive doubling period, so taking the least one suffices. -/
def movingGridRateLaw : Prop :=
  ∀ q P : ℕ → ℕ, (∀ᶠ n in atTop, 0 < q n ∧ 0 < P n ∧ 2^(P n) ≡ 1 [MOD q n]) →
    Tendsto (fun n ↦ log (oddPrime n)^8 * P n / (oddPrime n : ℝ) ^ (1/6 : ℝ))
      atTop (𝓝 0) →
    Tendsto (fun n ↦ powerGridError n (q n) ^ ((n:ℝ)⁻¹)) atTop (𝓝 (1/2))

/-- Even fixed multipliers are included by shifting the digit index. -/
def fixedPowerRateLaw : Prop :=
  ∀ q : ℕ, 0 < q → Tendsto (fun n ↦ powerGridError n q ^ ((n:ℝ)⁻¹)) atTop (𝓝 (1/2))

end RokickiConstant.Stammer
