/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitRaw
import research.DigitBoundary

/-! # Uncentered angular tests for the actual series of ρ -/

open Filter Topology Finset Real
namespace RokickiConstant.Angular
open DampedRace

theorem rawBit_digits (i : ℕ) : rawBit digits i = (rokickiDigit i : ℝ) := by
  unfold rawBit digits
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (rokickiDigit_le_one i))]

theorem digitSeries_eq_raw : digitSeries = weightedSeries (rawBit digits) := by
  funext z
  simp [weightedSeries,digitSeries,rawBit_digits]

theorem primeRawLaw_proof : primeRawLaw := by
  intro S hS
  rw [normal_digits,digitSeries_eq_raw]
  exact (rawClassificationLaw_proof S).mp hS digits

theorem prime_one : Raw.moment (fun i ↦ 2 * rawBit digits i) 1 := by
  intro J hJ
  apply include_translates (a := fun i ↦ 2*rawBit digits i) (L := 1) (card_pos.mp (by omega))
  intro I hi hc
  rw [scale_mean]
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (show I.card = 1 by omega)
  subst I
  simp only [mem_singleton] at hi
  subst j
  simpa [productMean,rawBit_digits,halfDigitMean] using halfDigitMean_proof

theorem primeDescentLaw_proof : primeDescentLaw := by
  intro m hm
  rw [digitSeries_eq_raw]
  intro h j hj hjm
  apply (rawOrder_iff digits hj).mpr
  exact Raw.oneOrderLaw_proof _ (twice_bounds digits) m hm prime_one
    ((rawOrder_iff digits (by omega : 0 < m)).mp h) j hjm

end RokickiConstant.Angular

#print axioms RokickiConstant.Angular.primeRawLaw_proof
#print axioms RokickiConstant.Angular.primeDescentLaw_proof
