/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MahlerAllBasesTargets
import RokickiConstant.General.CharacterSeries

/-! # Mahler independence for the native series of residue weights -/

open PowerSeries
open scoped LaurentSeries RatFunc

namespace RokickiConstant

/-- The coefficient at degree n + 1 is the weight of the nth prime coprime to q. -/
noncomputable def nativeWeightSeries {q : ℕ} [NeZero q] {K : Type*} [Field K]
    (w : (ZMod q)ˣ → K) : PowerSeries K :=
  X * mk (w ∘ coprimePrimeUnit q)

/-- Independence of one and the iterated radix dilations of a native class-weight series. -/
def IndependentNativeWeightDilates {q : ℕ} [NeZero q] (K : Type*) [Field K] (b : ℕ)
    (hb : b ≠ 0) (w : (ZMod q)ˣ → K) : Prop :=
  LinearIndependent (RatFunc K) fun i : Option ℕ ↦ i.elim 1 fun j ↦
    ((expand (b ^ j) (pow_ne_zero _ hb) (nativeWeightSeries w) : PowerSeries K) :
      LaurentSeries K)

end RokickiConstant
