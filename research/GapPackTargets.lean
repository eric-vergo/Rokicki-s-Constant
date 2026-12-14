/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapStageTargets

/-! # Finite certificates for packing a translated cluster of consecutive primes -/

open Finset
namespace RokickiConstant.GapModel

/-- Slots are assigned by actual prime index. Group starts may be any subsequence.
A translation of size Λ and diameter Λ use much less than the reserved separation. -/
def slotLaw : Prop :=
  ∀ Λ : ℕ, 0 < Λ → ∃ (Q : ℕ) (z : ℕ → ℕ), 0 < Q ∧
    ∀ n : ℕ, 2*Q < primes n →
      primes n ≤ z n ∧ z n + 2*Λ ≤ primes n + 2*Q ∧ z n ≡ primes n [MOD Λ] ∧
      ∀ m > n, z n + 5*Λ < z m

/-- A common integral translation realizes the same weighted increment as a
virtual binary vector. The bound is independent of the number of bits. -/
def commonLiftLaw : Prop :=
  ∀ (μ Λ k : ℕ) (d : ℕ → ℕ), 0 < k → μ*(2^k-1) ∣ Λ → (∀ i, d i ≤ 1) →
    ∃ t : ℕ, μ ∣ t ∧ t ≤ Λ ∧
      (∑ i ∈ range k, t * 2^(k-1-i)) = ∑ i ∈ range k, Λ * d i * 2^(k-1-i)

end RokickiConstant.GapModel
