/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapModLocal
import research.GapModConverse

/-! # A growing binary congruence grid and fixed-length clusters -/

open Filter MeasureTheory Real
namespace RokickiConstant.GapModel
namespace MovingMod

/-- The additional input at the log i scale. -/
def fixedClusters : Prop :=
  ∀ k : ℕ, ∃ H : ℕ, ∀ N : ℕ, ∃ n ≥ N, primes (n+k) - primes n ≤ H

def binaryGrid (a : ℕ → ℕ) : ℕ → ℕ := fun i ↦ 2^(a i)

/-- Local volume bound. The divisor q removes the same factor from
the prefix grid that is lost when counting the possible tail widths. -/
def gridBoundLaw : Prop :=
  ∀ (Q : ℕ → ℕ) (A : ℝ), 0 < A → ∀ D m n k q : ℕ, m ≤ n → 1 ≤ n → 0 < q →
    q ∣ 2^(n-m) → (∀ i, m ≤ i → i < n → q ∣ Q i * 2^(n-1-i)) →
    (∀ i : Fin k, q ∣ Q (n+i)) →
    8*((primes (n+k):ℝ)-primes n+2*A*log (n+(k:ℝ))+q) ≤ (q:ℝ)*k →
    volume (bounded Q A D m) ≤ ENNReal.ofReal
      (((D:ℝ)+1)*2*A*((log (n+(k:ℝ))+1)/q)*(5/6:ℝ)^k)

/-- No bound on the number of changes or a common prescribed prefix. -/
def binaryGridLaw : Prop :=
  fixedClusters → ∀ a : ℕ → ℕ, Monotone a → (∀ i, a (i+1) ≤ a i+1) →
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in atTop, log i ≤ C * binaryGrid a i) →
    volume {y | ∃ x : ℕ → ℕ, StrictMono x ∧ HasSum (term x) y ∧
      (∀ᶠ i : ℕ in atTop, x i ≡ primes i [MOD binaryGrid a i]) ∧
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ i : ℕ in atTop, |(x i:ℝ)-primes i| ≤ A*log i} = 0

/-- At logarithmic order one even an arbitrary bounded rate is subcritical. -/
def finiteRateLaw : Prop :=
  ∀ Q : ℕ → ℕ, (∀ b : ℝ, b < 1 → ∀ᶠ i : ℕ in atTop, b * log (log i) ≤ log (Q i)) →
    ∀ r : ℝ, 0 ≤ r → volume (targets Q r) = 0

end MovingMod

end RokickiConstant.GapModel
