/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MahlerKernelTargets
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Polynomial Mahler recurrences normalized at the undilated term
-/

open PowerSeries
open scoped Polynomial

namespace RokickiConstant

/-- A normalized homogeneous polynomial Mahler identity with positive dilation exponents.
The order and all polynomial degrees are unrestricted. -/
def HasNormalizedMahlerEquation (K : Type*) [CommRing K] (b : ℕ) (hb : b ≠ 0)
    (F : PowerSeries K) : Prop :=
  ∃ (d : ℕ) (P : Fin d → K[X]), F = ∑ i,
    ((P i : K[X]) : PowerSeries K) * expand (b ^ (i.val + 1)) (pow_ne_zero _ hb) F

/-- A normalized polynomial Mahler recurrence allowing a polynomial forcing term. -/
def HasAffineMahlerEquation (K : Type*) [CommRing K] (b : ℕ) (hb : b ≠ 0)
    (F : PowerSeries K) : Prop :=
  ∃ (d : ℕ) (Q : K[X]) (P : Fin d → K[X]), F = (Q : PowerSeries K) + ∑ i,
    ((P i : K[X]) : PowerSeries K) * expand (b ^ (i.val + 1)) (pow_ne_zero _ hb) F

end RokickiConstant
