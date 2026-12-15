/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.BlockSumTargets
import research.PowerGridTargets

/-! # Order and spacing restrictions on close sums of prime blocks -/

open Filter Real Finset
namespace RokickiConstant.MixedPower

/-- A modular separation estimate for arbitrary integer combinations of blocks.
The shifts, number of terms and coefficients may depend on the length. -/
def signedBlockLaw : Prop :=
  ∀ C : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ᶠ m : ℕ in atTop, ∀ s q P : ℕ,
    s ≤ C*m → 0 < q → 0 < P → 2^P ≡ 1 [MOD q] →
    let p := (oddPrime (s+m) : ℝ)
    K * log p ^ 8 * P < p ^ (1/6 : ℝ) →
    ∀ (L : ℕ) (t : Finset ℕ) (c : ℕ → ℤ) (u : ℕ → ℕ) (h : ℤ),
      (∑ i ∈ t, c i * 2^(u i)) = (q:ℤ)*2^s →
      (2:ℝ)^L < 2^(2*m) *
        (|(∑ i ∈ t, (c i:ℝ) * blockValue L (u i)) - h * 2^L| +
          ((∑ i ∈ t, |(c i:ℝ)|) + |∑ i ∈ t, (c i:ℝ)|) / 2)

/-- The low-order obstruction to a close pair of sums also holds modulo
`2^L`. Only the valuation of the positive signed multiplier is bounded. -/
def blockSumOrderLaw : Prop :=
  ∀ C : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ᶠ L : ℕ in atTop,
    ∀ u v w z s q P : ℕ, ∀ h : ℤ,
    s ≤ C*L → 0 < q → 0 < P → 2^P ≡ 1 [MOD q] →
    (2:ℕ)^w + 2^z = 2^u + 2^v + q*2^s →
    |blockValue L w + blockValue L z - (blockValue L u + blockValue L v) - h * 2^L| ≤ 2^(L/4) →
    let p := (oddPrime (s+L/4) : ℝ)
    p ^ (1/6 : ℝ) ≤ K * log p ^ 8 * P

end RokickiConstant.MixedPower
