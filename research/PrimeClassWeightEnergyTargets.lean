/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeClassWeightTargets
import research.PrimeClassEnergyPair
import research.PrimeClassVarianceTargets

/-! # Local energy and projection with a mean-square lower bound -/

open Finset Filter Real
namespace RokickiConstant.PrimeClass

def weightedEnergyLaw : Prop :=
  ∀ (p : ℕ → ℕ) (v : ℕ → ℝ) (n H : ℕ), StrictMono p → H ≤ p n →
    ∀ P f, weightedBudget v n P f →
      ∑ x ∈ range (p (2*n)), rankWindow p v n H x ^ 2 ≤
        32 * (p (2*n):ℝ) * P^2 + 4 * (H:ℝ)^2 * ∑ i ∈ Ico n (2*n), f i

/-- D is a reciprocal lower bound for mean-square mass over this shell. -/
def weightedProjectionLaw (q : ℕ) : Prop :=
  ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ D H : ℕ, 0 < D → ∀ S : Finset ℕ,
    (∀ ℓ ∈ S, ℓ.Prime ∧ q < ℓ ∧ 8*D*H < ℓ ∧ (ℓ:ℝ) ≤ (log n)^A) →
    ∀ w : ℕ → ℝ, Function.Periodic w q → (∀ t, |w t| ≤ 1) →
    (n:ℝ) ≤ D * ∑ k ∈ Ico n (2*n), w (coprimePrime q k)^2 →
      H*n*mass S / 2 ≤ D * ∑ i ∈ range H, ∑ k ∈ Ico n (2*n),
        w (coprimePrime q k) * test w S H (coprimePrime q k - i)

end RokickiConstant.PrimeClass
