/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchUniformBlock
import research.PrimeSwitchUniformRotation

/-! # A negating power gives complementary half-periods -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

private theorem complement {a : ℤ} {q : ℕ} (hq : 0 < q) (hc : q.Coprime 2)
    (ha : ¬ q ∣ a.natAbs) (i : ℕ) : rootGridDigit a q i + rootGridDigit (-a) q i = 1 := by
  let z := (2:ℝ)^(i+1)*(a/q)
  have hz : (⌊z⌋:ℝ) < z := by
    refine lt_of_le_of_ne (Int.floor_le z) ?_
    intro e
    have ht : (2:ℤ)^(i+1)*a = (q:ℤ)*⌊z⌋ := by
      apply Int.cast_injective (α := ℝ)
      push_cast
      rw [e]
      unfold z
      field_simp
    have hd := Int.natAbs_dvd_natAbs.mpr (show (q:ℤ) ∣ 2^(i+1)*a from ⟨_,ht⟩)
    norm_num [Int.natAbs_mul,Int.natAbs_pow] at hd
    exact ha ((hc.pow_right _).dvd_of_dvd_mul_left hd)
  have he : ⌊-z⌋ = -⌊z⌋-1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [Int.lt_floor_add_one z]
  unfold rootGridDigit
  rw [Int.cast_neg,neg_div,mul_neg]
  change (⌊z⌋ % 2).toNat + (⌊-z⌋ % 2).toNat = 1
  rw [he]
  omega

private theorem half {k q : ℕ} (hq : 0 < q) (hc : q.Coprime 2) (hd : q ∣ 2^k+1)
    {a : ℤ} (ha : ¬ q ∣ a.natAbs) :
    ∑ i ∈ range (2*k), rootGridDigit a q i = k := by
  have ht := (ZMod.natCast_eq_zero_iff (2^k+1) q).mpr hd
  push_cast at ht
  have hx : (2 : ZMod q)^k = -1 := eq_neg_of_add_eq_zero_left ht
  have he : ((2^k*a:ℤ) : ZMod q) = ((-a:ℤ) : ZMod q) := by push_cast; rw [hx,neg_one_mul]
  rw [two_mul,sum_range_add,← sum_add_distrib]
  simpa using (sum_congr (s₁ := range k) rfl fun i _ ↦
    (show rootGridDigit a q i + rootGridDigit a q (k+i) = 1 by
      rw [← digit_shift,digit_of_congr hq he,complement hq hc ha i]))

theorem negatingWeightLaw_proof : negatingWeightLaw := by
  intro k M D hk hM hD hd u hu i j
  have hc : (M*D).Coprime 2 := by
    apply Nat.Coprime.of_dvd_left hd
    have ht := dvd_pow_self 2 hk.ne'
    exact (show Odd (2^k+1) by rw [Nat.odd_iff]; omega).coprime_two_right
  rw [half (by positivity) hc hd (nonintegral hu hc i j),
    half (by positivity) hc hd (fun h ↦ hu ((dvd_mul_left D M).trans h))]

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.negatingWeightLaw_proof
