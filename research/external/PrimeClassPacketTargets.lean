/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeClassMixedTargets

/-! # Scales for a packet of auxiliary primes and its quantitative budget -/

open Finset Filter Real
namespace RokickiConstant.PrimeClass
open MarkedMoments.Lag.Binary

/-- A physical width chosen independently of the partition or the budget. -/
def packetLaw (q : ℕ) : Prop :=
  ∀ K : ℕ, 4 ≤ K → ∀ᶠ n : ℕ in atTop,
    ∃ H R : ℕ, ∃ S : Finset ℕ,
      0 < H ∧ H ≤ n ∧ (H:ℝ) ≤ (log n)^K ∧ (log n)^K ≤ 2*(H:ℝ) ∧
      (R:ℝ) ≤ (log n)^(2*K+2) ∧ 16 * (q:ℝ) * R^4 * H ≤ n ∧
      1 ≤ 4 * log n * mass S ∧
      ∀ ℓ ∈ S, ℓ.Prime ∧ q < ℓ ∧ 8*H < ℓ ∧ ℓ ≤ R

/-- The log exponent loses only a constant beyond twice the rank exponent. -/
def costLaw (q : ℕ) [NeZero q] : Prop :=
  ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ P : ℕ, (P:ℝ) ≤ (log n)^A →
    ∀ w : (ZMod q)ˣ → Fin 2, ∀ f, budget (digits w) n P f →
      (n:ℝ) ≤ 1200 * (log n)^(2*A+6) * ∑ i ∈ Ico n (2*n), f i

end RokickiConstant.PrimeClass
