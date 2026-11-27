/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.Automatic
import RokickiConstant.General.ReductionModP

/-! # Independence of all radix dilations of the actual prime series -/

open PowerSeries
open scoped LaurentSeries RatFunc

namespace RokickiConstant

/-- The constant series one and every nonnegative radix iterate of the original prime
series are linearly independent over the rational function field. -/
def IndependentRokickiDilates (K : Type*) [Field K] (b : ℕ) (hb : b ≠ 0) : Prop :=
  LinearIndependent (RatFunc K) fun i : Option ℕ ↦ i.elim 1 fun j ↦
    ((expand (b ^ j) (pow_ne_zero _ hb) (mk fun n ↦ (rokickiCoeff n : K)) : PowerSeries K) :
      LaurentSeries K)

end RokickiConstant
