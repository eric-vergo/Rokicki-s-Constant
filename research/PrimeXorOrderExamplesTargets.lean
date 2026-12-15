/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorOrderTargets

/-! # Explicit sparse and cofinite sets of sign orders -/

open Finset Filter Topology Real
namespace RokickiConstant.PrimeXor
open GapWords DampedRace

/-- For the actual odd-prime marks, the factorial orders alone suffice. -/
def factorialOrderLaw : Prop :=
  rokickiConstant.IsNormal 2 ↔ Tendsto (orderScore (Set.range Nat.factorial) digits) atTop (𝓝 0)

/-- Deleting all products of at most R signs preserves the criterion for every fixed R. -/
def deleteOrdersLaw : Prop :=
  ∀ R : ℕ, ∀ x : ℕ → Bit, Normal x ↔
    Tendsto (orderScore {k | R < k} x) atTop (𝓝 0)

/-- Powers of two admit a nonnormal stream with vanishing score. -/
def twoPowersFail : Prop :=
  ∃ x : ℕ → Bit, ¬Normal x ∧
    Tendsto (orderScore (Set.range (fun k : ℕ ↦ 2^k)) x) atTop (𝓝 0)

end RokickiConstant.PrimeXor
