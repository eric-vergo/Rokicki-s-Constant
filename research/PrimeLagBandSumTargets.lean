/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandGlobalTargets

/-! # Summing collisions restricted to a set of visible prime divisors -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band

/-- An exceptional prime must pin one shift or identify two of them. -/
def visibleAt {m : ℕ} (a : Fin m → ℕ) (p : ℕ) : Prop :=
  (∃ i, p ∣ a i) ∨ ∃ i j, i ≠ j ∧ a i ≡ a j [MOD p]

/-- A weighted sum with a common set of visible primes costs only its Euler factors.
The exponent is independent of the shifts, coefficients, cutoff and test. -/
def jointSumLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ y : ℕ, 2 ≤ y → ∀ m : ℕ, ∀ σ : Fin 4 → Fin m,
    Function.Surjective σ → ∀ (ι : Type) (T : Finset ι) (w : ι → ℝ) (a : ι → Fin m → ℕ)
    (S : Finset ℕ), S ⊆ allPrimes y →
    (∀ i ∈ T, w i ≠ 0 → ∀ p ∈ allPrimes y, visibleAt (a i) p → p ∈ S) →
    ∀ U : ℝ, 0 ≤ U →
    (∀ e : ℕ → Label m, |∑ i ∈ T, w i * event (allPrimes y) e (a i)| ≤ U) →
    |∑ i ∈ T, w i * jointMean y σ (a i)| ≤
      C * (log y)^(4-m) * U * (∏ p ∈ S, (p:ℝ)/(p-1))^k

end RokickiConstant.MarkedMoments.Lag.Band
