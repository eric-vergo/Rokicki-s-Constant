/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DampedRaceWalsh

/-! # Sparse tests for normality by the number of distinct marked positions -/

open Finset Filter Topology
namespace RokickiConstant.DampedRace
open GapWords

/-- A set of permitted orders contains a positive multiple of every positive integer. -/
def meetsMultiples (S : Set ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∃ k ∈ S, 0 < k ∧ d ∣ k

/-- Normality from vanishing sign products at the selected orders alone. -/
def sparseLaw : Prop :=
  ∀ S : Set ℕ, meetsMultiples S → ∀ x : ℕ → Bit,
    Normal x ↔ ∀ J : Finset ℕ, J.Nonempty → J.card ∈ S →
      Tendsto (bias x J) atTop (𝓝 0)

/-- The orders available from lag one after filtering the signs in a squared average. -/
def sparseEvenLaw : Prop :=
  ∀ S : Set ℕ, meetsMultiples S → ∀ x : ℕ → Bit,
    Normal x ↔ ∀ J : Finset ℕ, J.Nonempty → Even J.card → 2 * J.card ∈ S →
      Tendsto (bias x J) atTop (𝓝 0)

end RokickiConstant.DampedRace
