/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeClassTargets
import ErdosProblems.Erdos696.SiegelWalfisz

/-! # Progression estimates at native prime ranks -/

open Finset Filter Real Erdos696
namespace RokickiConstant.PrimeClass

/-- The first omitted prime gives the strict physical cutoff. -/
noncomputable def main (q i : ℕ) : ℝ :=
  li (↑(coprimePrime q i - 1) : ℝ)

noncomputable def count (q i m a : ℕ) : ℝ :=
  ∑ j ∈ range i, if coprimePrime q j ≡ a [MOD m] then (1 : ℝ) else 0

/-- The varying modulus must include q to ensure primes counted are all eligible. -/
def progressionLaw (q : ℕ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, 0 < m → q ∣ m → (m:ℝ) ≤ (log n)^A → ∀ a : ℕ, a.Coprime m →
      |count q n m a - main q n / m.totient| ≤ C * swError c n

end RokickiConstant.PrimeClass
