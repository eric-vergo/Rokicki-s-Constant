/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandSumTargets
import research.PrimeLagMassTargets

/-! # Two ways of paying for visible prime divisors -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band
open PrimeTupleSelberg

/-- A single point uses a divisor loss that has all fixed moments. -/
def jointPointLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ y : ℕ, 2 ≤ y → ∀ m : ℕ, ∀ σ : Fin 4 → Fin m,
    Function.Surjective σ → ∀ a : Fin m → ℕ, ∀ q : ℕ, 0 < q →
    (∀ p ∈ allPrimes y, visibleAt a p → p ∣ q) →
    |jointMean y σ a| ≤ C * (log y)^(4-m) * tripleLoss q^k

/-- For many offsets, pay a power of log H and preserve signed cancellation. -/
def jointHeightLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ y : ℕ, 2 ≤ y → ∀ m : ℕ, ∀ σ : Fin 4 → Fin m,
    Function.Surjective σ → ∀ H : ℕ, 2 ≤ H →
    ∀ (ι : Type) (T : Finset ι) (w : ι → ℝ) (a : ι → Fin m → ℕ),
    (∀ i ∈ T, w i ≠ 0 → Function.Injective (a i) ∧ ∀ j, a i j ∈ Ioc 0 H) →
    ∀ U : ℝ, 0 ≤ U →
    (∀ e : ℕ → Label m, |∑ i ∈ T, w i * event (allPrimes y) e (a i)| ≤ U) →
    |∑ i ∈ T, w i * jointMean y σ (a i)| ≤ C * (log y)^(4-m) * U * (log H)^k

end RokickiConstant.MarkedMoments.Lag.Band
