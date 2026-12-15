/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeClassLeadTargets
import research.PrimeClassVarianceTargets

/-! # Projection on a packet of primes longer than the physical window -/

open Finset Filter Real
namespace RokickiConstant.PrimeClass

/-- Every reduced progression with modulus q or qℓ has the same shell main term
before division by its totient. -/
def accurate (q n ℓ : ℕ) (L E : ℝ) : Prop :=
  ∀ m : ℕ, m = q ∨ m = q*ℓ → ∀ a : ℕ, a.Coprime m →
    |(count q (2*n) m a - count q n m a) - L / m.totient| ≤ E

/-- Off the diagonal the shifted prime hits exactly one reduced class modulo ℓ. -/
def mixedLaw (q : ℕ) : Prop :=
  ∀ ℓ n i j : ℕ, ℓ.Prime → q < ℓ → i < ℓ → j < ℓ → i ≠ j → i ≤ n →
    ∀ L E : ℝ, accurate q n ℓ L E → 0 ≤ E →
    ∀ w : ℕ → ℝ, Function.Periodic w q → (∀ t, |w t| ≤ 1) →
      |∑ k ∈ Ico n (2*n), w (coprimePrime q k) * w (coprimePrime q k - i + j) *
        atom ℓ (coprimePrime q k - i + j)| ≤ 2*n/(ℓ:ℝ)^2 + 2*(q:ℝ)*E

/-- No condition on the number of positive classes is used for this projection. -/
def projectionLaw (q : ℕ) : Prop :=
  ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, ∀ S : Finset ℕ,
    (∀ ℓ ∈ S, ℓ.Prime ∧ q < ℓ ∧ 8*H < ℓ ∧ (ℓ:ℝ) ≤ (log n)^A) →
    ∀ w : ℕ → ℝ, Function.Periodic w q → (∀ t, |w t| ≤ 1) →
    (∀ k, |w (coprimePrime q k)| = 1) →
      H*n*mass S / 2 ≤
        ∑ i ∈ range H, ∑ k ∈ Ico n (2*n),
          w (coprimePrime q k) * test w S H (coprimePrime q k - i)

end RokickiConstant.PrimeClass
