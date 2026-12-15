/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorOrderBridgeTargets

/-! # A cyclic parity code when the retained orders miss a family of multiples -/

open Finset Filter Topology
namespace RokickiConstant.PrimeXor
open GapWords DampedRace

/-- Normality on the alphabet of binary s-blocks, in sign coordinates. -/
def blockNormal (s : ℕ) (x : ℕ → Bit) : Prop :=
  ∀ I : Finset ℕ, I.Nonempty →
    Tendsto (fun N : ℕ ↦ (∑ m ∈ range N, character x I (s*m)) / N) atTop (𝓝 0)

/-- Rotate within each aligned s-block. -/
def rotate (s n : ℕ) : ℕ := n / s * s + ((n % s + 1) % s)

/-- Adjacent XOR on a cycle makes each output block have even parity. -/
def parityCode (s : ℕ) (x : ℕ → Bit) (n : ℕ) : Bit := x (rotate s n) - x n

/-- A fair block source supplies a nonnormal stream passing the filtered test. -/
def parityCounterLaw : Prop :=
  ∀ (S : Set ℕ) (s : ℕ), 2 ≤ s → (∀ k : ℕ, 0 < k → s ∣ k → k ∉ S) →
    ∀ x : ℕ → Bit, blockNormal s x →
      ¬Normal (parityCode s x) ∧ Tendsto (orderScore S (parityCode s x)) atTop (𝓝 0)

/-- The only source existence needed for the negative direction. -/
def blockSourceLaw : Prop := ∀ s : ℕ, 2 ≤ s → ∃ x : ℕ → Bit, blockNormal s x

end RokickiConstant.PrimeXor
