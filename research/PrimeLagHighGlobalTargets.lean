/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighTargets
import research.PrimeLagBandVisibleTargets

/-! # A bounded sum of generic and exceptional costs at each fixed order -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band.High
open PrimeTupleSelberg

/-- Unit average of the tests with common cutoff and with the prescribed repetitions. -/
noncomputable def jointMean {l m : ℕ} (y : ℕ) (σ : Fin l → Fin m) (a : Fin m → ℕ) :=
  ∏ j ∈ range (y+1), unitMean (primes y j) (20+j) σ a

/-- For m distinct shifts the unexceptional cost is at most (log y)^(l-m).
Each exception, including a collision of several shifts, costs a reciprocal prime. -/
def jointExpansionLaw (l : ℕ) : Prop :=
  ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ y : ℕ, 2 ≤ y → ∀ m : ℕ, ∀ σ : Fin l → Fin m,
    Function.Surjective σ → ∃ c : (↥(allPrimes y) → Label m) → ℝ,
      (∀ a : Fin m → ℕ, jointMean y σ a =
        ∑ e, c e * event (allPrimes y) (extendLabel e) a) ∧
      ∀ e, |c e| ≤ C * (log y)^(l-m) * ∏ p : ↥(allPrimes y), cost K p.val (e p)

/-- A weighted sum with a common set of visible primes costs only its Euler factors.
The exponent is independent of the shifts, coefficients, cutoff and test. -/
def jointSumLaw (l : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ y : ℕ, 2 ≤ y → ∀ m : ℕ, ∀ σ : Fin l → Fin m,
    Function.Surjective σ → ∀ (ι : Type) (T : Finset ι) (w : ι → ℝ) (a : ι → Fin m → ℕ)
    (S : Finset ℕ), S ⊆ allPrimes y →
    (∀ i ∈ T, w i ≠ 0 → ∀ p ∈ allPrimes y, visibleAt (a i) p → p ∈ S) →
    ∀ U : ℝ, 0 ≤ U →
    (∀ e : ℕ → Label m, |∑ i ∈ T, w i * event (allPrimes y) e (a i)| ≤ U) →
    |∑ i ∈ T, w i * jointMean y σ (a i)| ≤
      C * (log y)^(l-m) * U * (∏ p ∈ S, (p:ℝ)/(p-1))^k

/-- A single point uses a divisor loss that has all fixed moments. -/
def jointPointLaw (l : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ y : ℕ, 2 ≤ y → ∀ m : ℕ, ∀ σ : Fin l → Fin m,
    Function.Surjective σ → ∀ a : Fin m → ℕ, ∀ q : ℕ, 0 < q →
    (∀ p ∈ allPrimes y, visibleAt a p → p ∣ q) →
    |jointMean y σ a| ≤ C * (log y)^(l-m) * tripleLoss q^k

/-- For many offsets, pay a power of log H and preserve signed cancellation. -/
def jointHeightLaw (l : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ y : ℕ, 2 ≤ y → ∀ m : ℕ, ∀ σ : Fin l → Fin m,
    Function.Surjective σ → ∀ H : ℕ, 2 ≤ H →
    ∀ (ι : Type) (T : Finset ι) (w : ι → ℝ) (a : ι → Fin m → ℕ),
    (∀ i ∈ T, w i ≠ 0 → Function.Injective (a i) ∧ ∀ j, a i j ∈ Ioc 0 H) →
    ∀ U : ℝ, 0 ≤ U →
    (∀ e : ℕ → Label m, |∑ i ∈ T, w i * event (allPrimes y) e (a i)| ≤ U) →
    |∑ i ∈ T, w i * jointMean y σ (a i)| ≤ C * (log y)^(l-m) * U * (log H)^k

end RokickiConstant.MarkedMoments.Lag.Band.High
