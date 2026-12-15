/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapEntropyTargets
import RokickiConstant.Defs

/-! # Recovering prime gaps and Rokicki's constant from integer tail observations -/

open Finset
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

/-- Reconstruct the odd-prime sequence from a stream of nonnegative integers. -/
def decodeOdd (Y : ℕ → ℕ) (n : ℕ) : ℕ :=
  3 + ∑ j ∈ range n, 2*(Y (j+1) - Y (j+2)/2)

/-- Read bit one of each reconstructed odd prime in order. -/
noncomputable def decodeRokicki (Y : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, (if decodeOdd Y n % 4 = 3 then (1:ℝ) else 0) / 2^(n+1)

/-- The initial prime 2 is omitted, and the first reconstructed prime is 3. -/
def tailDecodeLaw : Prop :=
  let Y := fun i ↦ ⌊gapTail i⌋₊
  (∀ i : ℕ, 1 ≤ i → 2*Y i = Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i + 2*(Y (i+1)/2)) ∧
  (∀ n : ℕ, decodeOdd Y n = Nat.nth Nat.Prime (n+1)) ∧
  decodeRokicki Y = Real.rokickiConstant

end RokickiConstant.GapCarry
