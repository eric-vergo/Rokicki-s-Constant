/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandMassTargets
import research.PrimeLagBandLabelTargets

/-! # Summable errors for a product of capped prime bands -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band

/-- Unit average of the four tests with common cutoff and with the prescribed repetitions. -/
noncomputable def jointMean {m : ℕ} (y : ℕ) (σ : Fin 4 → Fin m) (a : Fin m → ℕ) :=
  ∏ j ∈ range (y+1), unitMean (primes y j) (20+j) σ a

noncomputable def cost {m : ℕ} (K : ℝ) (p : ℕ) (e : Label m) : ℝ :=
  if e.isSome then K / p else 1

def extendLabel {B : Finset ℕ} {m : ℕ} (e : ↥B → Label m) (p : ℕ) : Label m :=
  if hp : p ∈ B then e ⟨p,hp⟩ else none

/-- For m distinct shifts the unexceptional cost is at most (log y)^(4-m).
Each exception, including a collision of several shifts, costs a reciprocal prime. -/
def jointExpansionLaw : Prop :=
  ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ y : ℕ, 2 ≤ y → ∀ m : ℕ, ∀ σ : Fin 4 → Fin m,
    Function.Surjective σ → ∃ c : (↥(allPrimes y) → Label m) → ℝ,
      (∀ a : Fin m → ℕ, jointMean y σ a =
        ∑ e, c e * event (allPrimes y) (extendLabel e) a) ∧
      ∀ e, |c e| ≤ C * (log y)^(4-m) * ∏ p : ↥(allPrimes y), cost K p.val (e p)

end RokickiConstant.MarkedMoments.Lag.Band
