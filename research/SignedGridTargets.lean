/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PowerRateTargets

/-! # Obstruction for binary summands with signed, unbounded coefficients -/

open Filter Real Topology Finset
namespace RokickiConstant.Stammer

/-- At each depth k from N through n the distance to every integer is at
least λ. Removing t signed terms loses at most (2/λ)^t times their core product. -/
def signedGridLoss : Prop :=
  ∀ (n N : ℕ) (y r : ℝ), N ≤ n → 0 < r → r ≤ 1 →
    (∀ k, N ≤ k → k ≤ n → ∀ a : ℤ, r ≤ |(2:ℝ)^k * y - a|) →
    ∀ (s : Finset ℕ) (u : ℕ → ℤ) (v : ℕ → ℕ), (∀ i ∈ s, u i ≠ 0) →
      (2:ℝ)^(n-N) * r ≤
        |(2:ℝ)^n * y - ∑ i ∈ s, (u i : ℝ) * 2^(v i)| *
          (∏ i ∈ s, |(u i : ℝ)|) * (2/r)^s.card

/-- For every ε > 0 a single threshold excludes every choice of signed
numerator terms. Odd coefficients pay exactly the product outside {2}. -/
def signedGridLaw : Prop :=
  ∀ q P : ℕ → ℕ, (∀ᶠ n in atTop, 0 < q n ∧ 0 < P n ∧ 2^(P n) ≡ 1 [MOD q n]) →
    Tendsto (fun n ↦ log (oddPrime n)^8 * P n / (oddPrime n : ℝ) ^ (1/6 : ℝ))
      atTop (𝓝 0) →
    ∀ (t : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (s : Finset ℕ)
      (u : ℕ → ℤ) (v : ℕ → ℕ), s.card ≤ t → (∀ i ∈ s, u i ≠ 0) →
      let D := (q n:ℝ) * 2^n
      1 / D^ε < |rokickiConstant - (∑ i ∈ s, (u i : ℝ) * 2^(v i)) / D| *
        ∏ i ∈ s, |(u i : ℝ)|

end RokickiConstant.Stammer
