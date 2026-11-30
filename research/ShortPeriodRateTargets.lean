/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ThirdGridPrimeClusters

/-! # Power bounds for periodic stretches of the prime digits -/

open Filter Real

namespace RokickiConstant.ThirdGrid

/-- The localized prime-tuple input at length exponent θ and fixed cluster size r. -/
def ClusterSizeAt (r : ℕ) (θ : ℝ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ (W : ℕ) (b : Fin k → ℕ), 0 < W → Function.Injective b →
    Admissible W b → ∀ᶠ X : ℕ in atTop, ∃ t, X ≤ t ∧
      t ≤ X + ⌈(X : ℝ) ^ θ⌉₊ ∧ ∃ v : Fin r → Fin k,
        StrictMono (fun i ↦ b (v i)) ∧ ∀ i, (W * t + b (v i)).Prime

/-- Every stretch represented by a fixed-period word has length at most K times the stated
power of its initial absolute odd-prime index. The word may change with each stretch. -/
def periodicLengthBound (P : ℕ) (β : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ (w : ℕ → ℕ) (L : ℕ),
    (∀ j < L, rokickiDigit (n+j) = w ((n+j)%P)) → (L : ℝ) ≤ K*(n : ℝ)^β

end RokickiConstant.ThirdGrid
