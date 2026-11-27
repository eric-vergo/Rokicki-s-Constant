/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.ResidueRuns
import Mathlib.Data.ZMod.Units

/-! # Native prime readings at different moduli -/

namespace RokickiConstant

/-- The shift counts primes lost when passing from the native modulus to a multiple. -/
def exceptionalPrimeCount (q Q : ℕ) : ℕ := (Q.primeFactors \ q.primeFactors).card

/-- The number of native primes at most the common modulus, including exceptional primes. -/
def commonCutCount (q Q : ℕ) : ℕ := Nat.count (fun p ↦ p.Prime ∧ p.Coprime q) (Q + 1)

/-- Finite rational prefix using the native prime enumeration. -/
noncomputable def nativePrimePrefix (q b n : ℕ) [NeZero q] (w : (ZMod q)ˣ → ℚ) : ℚ :=
  ∑ j ∈ Finset.range n, w (coprimePrimeUnit q j) / b ^ (j + 1)

/-- The native reading equals the scaled common reading plus its explicit rational prefix
correction. Scaling retains the positions of the omitted primes. -/
def CommonModulusTransfer {q Q : ℕ} [NeZero q] [NeZero Q] (hq : q ∣ Q) (b : ℕ)
    (w : (ZMod q)ˣ → ℚ) : Prop :=
  let W := w ∘ ZMod.unitsMap hq
  let s := (1 : ℚ) / b ^ exceptionalPrimeCount q Q
  Real.weightedResidueConstant q b w =
    ((nativePrimePrefix q b (commonCutCount q Q) w -
      s * nativePrimePrefix Q b (commonCutCount Q Q) W : ℚ) : ℝ) +
      (s : ℝ) * Real.weightedResidueConstant Q b W

end RokickiConstant
