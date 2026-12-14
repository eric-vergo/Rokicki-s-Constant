/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapPackTargets

/-! # Simultaneous choice of packing parameters at every threshold -/

open Filter Finset
namespace RokickiConstant.GapModel

/-- Parameters at one bound B on preserved gaps. -/
structure Level (M B : ℕ) where
  /-- Maximum number of entries in a late chain. -/
  K : ℕ
  /-- Displacement for each virtual binary option. -/
  lift : ℕ
  /-- Window length. -/
  Q : ℕ
  /-- First slot for a translated group starting at a given index. -/
  z : ℕ → ℕ
  length_pos : 0 < K
  window_pos : 0 < Q
  large : B*K < lift
  modulus : M * Nat.factorial B ∣ lift
  divisible : ∀ k : ℕ, 0 < k → k ≤ K → M * Nat.factorial B * (2^k-1) ∣ lift
  ends : ∀ᶠ n in atTop, ∃ i ∈ Ico n (n+K), B < step primes i
  slots : ∀ n : ℕ, 2*Q < primes n →
    primes n ≤ z n ∧ z n + 2*lift ≤ primes n + 2*Q ∧ z n ≡ primes n [MOD lift] ∧
    ∀ m > n, z n + 5*lift < z m

/-- The virtual lifts must increase weakly across all thresholds to realize an interval. -/
def levelsLaw : Prop :=
  ∀ M : ℕ, 0 < M → ∃ L : ∀ B, Level M B, Monotone fun B ↦ (L B).lift

end RokickiConstant.GapModel
