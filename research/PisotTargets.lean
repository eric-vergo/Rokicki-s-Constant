/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import RokickiConstant.General.ResidueRuns

/-! # Prime weights in the field of a Pisot base -/

namespace RokickiConstant.Pisot

variable {K : Type*} [Field K] [NumberField K]

/-- One expanding real embedding and strict contraction at every other embedding. -/
def contracts (ι : K →+* ℝ) (β : K) : Prop :=
  IsIntegral ℤ β ∧ 1 < ι β ∧
    ∀ σ : K →+* ℂ, σ ≠ Complex.ofRealHom.comp ι → ‖σ β‖ < 1

/-- The reading of the prescribed digits need not be a greedy expansion. -/
def runLaw (ι : K →+* ℝ) (β : K) : Prop :=
  ∀ {α : Type} [Fintype α] (s : ℕ → α), (∀ a L, ∃ n, ∀ i < L, s (n + i) = a) →
    ∀ w : α → K, (∃ x : K, (∑' n, ι (w (s n)) / (ι β)^(n+1)) = ι x) ↔
      ∀ u v, w u = w v

/-- The primes are enumerated from the first prime coprime to the modulus. -/
def primeLaw (ι : K →+* ℝ) (β : K) : Prop :=
  ∀ (q : ℕ) [NeZero q] (w : (ZMod q)ˣ → K),
    (∃ x : K, (∑' n, ι (w (coprimePrimeUnit q n)) / (ι β)^(n+1)) = ι x) ↔
      ∀ u v, w u = w v

end RokickiConstant.Pisot
