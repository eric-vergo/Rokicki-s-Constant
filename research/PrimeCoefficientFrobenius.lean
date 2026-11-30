/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeCoefficientDilates
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Frobenius powers and transcendence of the normalized prime coefficients -/

open PowerSeries
open scoped RatFunc LaurentSeries IntermediateField
namespace RokickiConstant.PrimeCoefficient

/-- At every prime the normalized coefficients are transcendental over the rational function
field, from the prime-run hypothesis alone and Frobenius in the prime field. -/
theorem transcendental_normalized_mod {p : ℕ} [hp : Fact p.Prime] (h : ShiuHypothesis (2 * p)) :
    Transcendental (RatFunc (ZMod p)) ((normalized (ZMod p) : PowerSeries (ZMod p)) :
      LaurentSeries (ZMod p)) := by
  let F := normalized (ZMod p)
  let f : LaurentSeries (ZMod p) := F
  have hn := hp.out.ne_zero
  have hx (j : ℕ) : expand (p ^ j) (pow_ne_zero _ hn) F = F ^ p ^ j := by
    have he : iterateFrobenius (ZMod p) p j = RingHom.id _ := Subsingleton.elim _ _
    rw [PowerSeries.expand]
    have hpow := MvPowerSeries.map_iterateFrobenius_expand (σ := Unit) p hn F j
    simpa only [he, MvPowerSeries.map_id, RingHom.id_apply, id_eq] using hpow
  have hi := (linearIndependent_dilates_zmod hp.out.two_le (dvd_refl p)
    (not_fg_normalized hp.out.two_le h)).comp Option.some (Option.some_injective _)
  intro halg
  let := IntermediateField.adjoin.finiteDimensional halg.isIntegral
  let E := IntermediateField.adjoin (RatFunc (ZMod p)) ({f} : Set (LaurentSeries (ZMod p)))
  let u : E := ⟨f,IntermediateField.mem_adjoin_simple_self _ _⟩
  apply Module.Finite.not_linearIndependent_of_infinite (R := RatFunc (ZMod p)) (fun j : ℕ ↦ u ^ p ^ j)
  apply LinearIndependent.of_comp (E.toSubmodule.subtype)
  have hh : (E.toSubmodule.subtype ∘ fun j : ℕ ↦ u ^ p ^ j) =
      ((fun i : Option ℕ ↦ ((i.elim 1 (fun j ↦ expand (p ^ j) (pow_ne_zero _ hn) F) :
        PowerSeries (ZMod p)) : LaurentSeries (ZMod p))) ∘ Option.some) := by
    funext j
    change f ^ p ^ j = (HahnSeries.ofPowerSeries ℤ (ZMod p)) (expand (p ^ j) _ F)
    rw [hx, map_pow]
  rw [hh]
  exact hi

/-- Except in characteristic two, the literal prime series inherits transcendence
from its integral normalization, since the geometric correction is rational. -/
theorem transcendental_series_of_normalized (K : Type*) [Field K]
    (htwo : (2 : K) ≠ 0)
    (h : Transcendental (RatFunc K) ((normalized K : PowerSeries K) : LaurentSeries K)) :
    Transcendental (RatFunc K) ((series K : PowerSeries K) : LaurentSeries K) := by
  intro hs
  apply h
  have hg : IsAlgebraic (RatFunc K) (((mk (fun _ ↦ (1 : K))) : PowerSeries K) :
      LaurentSeries K) := by
    have he := geometric_dilate (K := K) 1 one_ne_zero
    simp only [expand_one, AlgHom.id_apply, pow_one] at he
    rw [he]
    exact isAlgebraic_algebraMap _
  have he : ((series K : PowerSeries K) : LaurentSeries K) -
      (((mk (fun _ ↦ (1 : K))) : PowerSeries K) : LaurentSeries K) =
      2 * ((normalized K : PowerSeries K) : LaurentSeries K) := by
    simp only [series_eq, map_add, map_mul, map_ofNat, add_sub_cancel_right]
  have ha : IsAlgebraic (RatFunc K) (2 : LaurentSeries K) := by
    simpa only [map_ofNat] using isAlgebraic_algebraMap (A := LaurentSeries K) (2 : RatFunc K)
  have hn : (2 : LaurentSeries K) ≠ 0 := by
    rw [← map_ofNat (HahnSeries.C : K →+* LaurentSeries K)]
    exact (map_ne_zero (HahnSeries.C : K →+* LaurentSeries K)).mpr htwo
  exact ha.of_mul (mem_nonZeroDivisors_of_ne_zero hn) (he ▸ hs.sub hg)

/-- The raw series modulo two is geometric. -/
theorem series_two : series (ZMod 2) = mk (fun _ ↦ (1 : ZMod 2)) := by
  rw [series_eq]
  have ht : (2 : PowerSeries (ZMod 2)) = 0 := by
    rw [← map_ofNat (C : ZMod 2 →+* PowerSeries (ZMod 2))]
    rw [show (2 : ZMod 2) = 0 by decide, map_zero]
  rw [ht, zero_mul, zero_add]

/-- At every odd prime the raw unbounded series reduces to a transcendental series. -/
theorem transcendental_series_mod_odd {p : ℕ} [hp : Fact p.Prime] (hodd : 2 < p)
    (h : ShiuHypothesis (2 * p)) :
    Transcendental (RatFunc (ZMod p)) ((series (ZMod p) : PowerSeries (ZMod p)) :
      LaurentSeries (ZMod p)) := by
  apply transcendental_series_of_normalized _ _ (transcendental_normalized_mod h)
  have hh := (ZMod.natCast_eq_natCast_iff' 2 0 p).not.mpr
    (by rw [Nat.mod_eq_of_lt hodd, Nat.zero_mod]; decide)
  simpa using hh

end RokickiConstant.PrimeCoefficient
