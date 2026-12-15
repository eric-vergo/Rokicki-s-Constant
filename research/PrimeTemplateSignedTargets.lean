/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeTemplateTargets

/-! # Signed binary corrections to nonconstant rational templates -/

open Finset Real Filter
namespace RokickiConstant.MarkedMoments.Lag.Template
open Stammer

/-- The exponent v denotes the term σ(v) / 2^v. -/
noncomputable def correction (s : Finset ℕ) (σ : ℕ → ℤ) : ℝ :=
  ∑ v ∈ s, (σ v : ℝ) / 2^v

/-- An error can only occur where a signed term lies among the next P+2 exponents.
The condition q ∤ |u| keeps the rational grid away from the endpoints. -/
def finiteSignedLaw : Prop :=
  ∀ (n P t q : ℕ) (u : ℤ), 0 < P → t ≤ n → 0 < q → 2^P ≡ 1 [MOD q] →
    ¬ q ∣ u.natAbs → ∀ (s : Finset ℕ) (σ : ℕ → ℤ), (∀ v ∈ s, |σ v| = 1) →
      |rokickiConstant - ((u:ℝ) / (2^t*q) + correction s σ)| ≤ 1 / 2^(2*n+P+1) →
        errors n (rootGridDigit u (2^t*q)) ≤
          (P+2) * (s ∩ Ioc n (2*n+P+1)).card

/-- The count only charges signed terms in the specified exponent interval. -/
def signedLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ P : ℕ, 0 < P → (P:ℝ) ≤ (log n)^A →
      ∀ (u : ℤ) (t q : ℕ), t ≤ n → 0 < q → 2^P ≡ 1 [MOD q] → ¬ q ∣ u.natAbs →
        ∀ (s : Finset ℕ) (σ : ℕ → ℤ), (∀ v ∈ s, |σ v| = 1) →
          |rokickiConstant - ((u:ℝ) / (2^t*q) + correction s σ)| ≤ 1 / 2^(2*n+P+1) →
            c*n ≤ (P:ℝ)^(2+ε) * (s ∩ Ioc n (2*n+P+1)).card

end RokickiConstant.MarkedMoments.Lag.Template
