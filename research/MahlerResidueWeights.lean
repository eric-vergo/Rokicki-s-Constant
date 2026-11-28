/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MahlerNativeWeights
import research.MahlerResidueTransfer
import research.MahlerWeightAffine

/-! # Detecting formal prime-series independence in a finite residue field -/

open PowerSeries
open scoped Polynomial LaurentSeries RatFunc

namespace RokickiConstant

/-- A native weight that takes two distinct values in a finite residue field of
characteristic dividing the radix has independent dilations after any field embedding. -/
theorem ShiuHypothesis.independentNativeWeightDilates_of_residue
    {A k K : Type} [CommRing A] [Field k] [Finite k] [Field K] {p b q : ℕ}
    [NeZero q] [CharP k p] (hp : p.Prime) (hb : 2 ≤ b) (hpb : p ∣ b)
    (h : ShiuHypothesis q) (red : A →+* k) (hred : Function.Surjective red)
    (inc : A →+* K) (hinc : Function.Injective inc) (w : (ZMod q)ˣ → A)
    {u v : (ZMod q)ˣ} (huv : red (w u) ≠ red (w v)) :
    IndependentNativeWeightDilates K b (by omega) (inc ∘ w) := by
  let f : PowerSeries A := X * mk (w ∘ coprimePrimeUnit q)
  let V (i : Option ℕ) := i.elim 1 fun j ↦ expand (b ^ j) (pow_ne_zero _ (by omega)) f
  have hm (T : Type) [Field T] (φ : A →+* T) (i : Option ℕ) :
      map φ (V i) = i.elim 1 fun j ↦ expand (b ^ j) (pow_ne_zero _ (by omega))
        (nativeWeightSeries (φ ∘ w)) := by
    cases i with
    | none => simp [V]
    | some j =>
      simp only [V, Option.elim_some, f, map_expand, map_mul, map_X, nativeWeightSeries]
      congr 3
  have hz := linearIndependent_dilates_of_kernelRank hb
    (fun D hD ↦ finiteMahlerDenominator_of_charP (K := k) hp hpb (D := D) hD)
    (h.not_fg_nativeWeightSeries (red ∘ w) huv hb)
  have hr := linearIndependent_ratFunc_iff.mpr hz
  have ht := linearIndependent_ratFunc_map_residue red hred inc hinc V
    (by simpa only [hm k red] using hr)
  unfold IndependentNativeWeightDilates
  convert ht using 1
  funext i
  rw [hm]
  cases i <;> simp

end RokickiConstant
