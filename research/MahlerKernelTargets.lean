/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.Automatic
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Linear spans of the arithmetic subsequences in a radix kernel
-/

namespace RokickiConstant

/-- All sequences obtained by fixing the low base-`b` digits of the index. -/
def radixKernel {α : Type*} (b : ℕ) (a : ℕ → α) : Set (ℕ → α) :=
  {f | ∃ m r : ℕ, r < b ^ m ∧ f = fun n ↦ a (n * b ^ m + r)}

/-- The base-`b` kernel of the actual prime coefficients spans a space of infinite
dimension over the rationals. The constant coefficient at index zero is included. -/
def InfiniteRokickiKernelRank (b : ℕ) : Prop :=
  ¬ (Submodule.span ℚ (radixKernel b fun n ↦ (rokickiCoeff n : ℚ))).FG

end RokickiConstant
