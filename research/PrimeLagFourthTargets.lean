/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagWeighted

/-! # Fourth moment transfer for the actual prime-index shell -/

open Filter Real Finset
namespace RokickiConstant.MarkedMoments
namespace Lag

/-- The test may be chosen separately in each shell. -/
noncomputable def projection (n H : ℕ) (T : ℕ → ℝ) : ℝ :=
  ∑ x ∈ range (oddPrime (2*n) + H), (2 * shellLead n H x * T x - T x ^ 2)

/-- Weight the fourth power by the number of sampled primes in each window. -/
noncomputable def weightedFourth (n H : ℕ) (T : ℕ → ℝ) : ℝ :=
  ∑ x ∈ range (oddPrime (2*n) + H), (window n H x).card * T x ^ 4

/-- A finite inequality for one choice of the width and test. -/
def fourthTransferLaw : Prop :=
  ∀ n H d : ℕ, ∀ T : ℕ → ℝ, ∀ κ C : ℝ, 0 < κ → 0 < C → 0 < H → 0 < n →
    ((oddPrime (2*n):ℝ) + H) * d^2 ≤ κ * H * n / 2 →
    κ * H * n ≤ projection n H T →
    weightedFourth n H T ≤ C * d^4 * H * (n:ℝ) →
    κ^4 * n^3 ≤ (256:ℝ) * C * d^4 * (lagMatches n d:ℝ)^3

/-- Both estimates must use the same test and width for each n and d. -/
def fourthInput : Prop :=
  ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (log n)^A →
      ∃ H : ℕ, 0 < H ∧ ((oddPrime (2*n):ℝ) + H) * d^2 ≤ κ * H * n / 2 ∧
        ∃ T : ℕ → ℝ, κ * H * n ≤ projection n H T ∧
          weightedFourth n H T ≤ C * d^4 * H * (n:ℝ)

end Lag

/-- A loss of exactly d^(4/3) in every fixed logarithmic range. -/
def primeLagFourthLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (log n)^A →
      ∀ a : ℕ, a ≤ 1 → c * n ≤ (d:ℝ)^((4:ℝ)/3) * lagCount n d a

end RokickiConstant.MarkedMoments
