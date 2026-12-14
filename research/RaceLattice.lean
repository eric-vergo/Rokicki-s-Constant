/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RaceLatticeTargets

/-! # Bounding the shifted lattice count without a coprimality assumption -/

open Finset

namespace RokickiConstant.MarkedMoments

private theorem class_count (a b r v : ℕ) (hab : a ≤ b) (hr : 0 < r) :
    |(#{i ∈ Ico a b | i ≡ v [MOD r]} : ℝ) - (b-a : ℕ) / (r : ℝ)| ≤ 1 := by
  let f := fun n : ℕ ↦ ((n : ℚ) - v) / r
  have hle : f a ≤ f b := by
    exact div_le_div_of_nonneg_right (sub_le_sub_right (by exact_mod_cast hab : (a : ℚ) ≤ b) (v : ℚ)) (by positivity)
  have he : (#{i ∈ Ico a b | i ≡ v [MOD r]} : ℤ) = ⌈f b⌉ - ⌈f a⌉ := by
    rw [Nat.Ico_filter_modEq_card _ _ hr, max_eq_left]
    exact sub_nonneg.mpr (Int.ceil_mono hle)
  have hq : |(#{i ∈ Ico a b | i ≡ v [MOD r]} : ℚ) - (b-a : ℕ) / (r : ℚ)| ≤ 1 := by
    rw [← Int.cast_natCast, he, Int.cast_sub, show ((b-a : ℕ) : ℚ) / r = f b - f a by
      rw [Nat.cast_sub hab]
      unfold f
      ring]
    rw [abs_le]
    constructor <;> linarith [Int.le_ceil (f a), Int.le_ceil (f b),
      Int.ceil_lt_add_one (f a), Int.ceil_lt_add_one (f b)]
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using
    (Rat.cast_le (K := ℝ)).mpr hq

private theorem shifted_class (d e h : ℕ) (he : 0 < e) (hg : d.gcd e ∣ h) :
    ∃ v, ∀ i : ℕ, d ∣ i ∧ e ∣ i+h ↔ i ≡ v [MOD d.lcm e] := by
  let b := h * (e-1)
  have hb : b + h ≡ 0 [MOD e] := by
    rw [Nat.modEq_zero_iff_dvd, show b + h = h * e by
      unfold b
      rw [← Nat.mul_succ, show (e - 1).succ = e by omega]]
    exact dvd_mul_left _ _
  have hh : 0 ≡ b [MOD d.gcd e] := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hg _)).symm
  obtain ⟨v, hv, hv'⟩ := Nat.chineseRemainder' hh
  refine ⟨v, fun i ↦ ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_lcm, ← Nat.modEq_zero_iff_dvd,
    ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun ⟨h1,h2⟩ ↦ ⟨h1.trans hv.symm, (Nat.ModEq.add_right_cancel' h
    (h2.trans hb.symm)).trans hv'.symm⟩,
    fun ⟨h1,h2⟩ ↦ ⟨h1.trans hv, ((h2.trans hv').add_right h).trans hb⟩⟩

theorem raceLatticeLaw_proof : raceLatticeLaw := by
  intro Y Z d e h hd he hz
  unfold crtDensity
  by_cases hg : d.gcd e ∣ h
  · obtain ⟨v, hv⟩ := shifted_class d e h he hg
    have hl : 0 < d.lcm e := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd.ne' he.ne')
    have hh : (h : ℝ) / d.lcm e ≤ h :=
      div_le_self (by positivity) (by exact_mod_cast hl)
    have ht := class_count Y (Z-h) (d.lcm e) v (by omega) hl
    simp only [hv, hg, ↓reduceIte, mul_one_div]
    rw [show Z - Y = (Z-h-Y) + h by omega, Nat.cast_add, add_div, ← sub_sub]
    exact (abs_sub _ _).trans (add_le_add ht (by rwa [abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ h / (d.lcm e : ℝ))]))
  · have hm (i : ℕ) : ¬(d ∣ i ∧ e ∣ i + h) := fun ⟨hi, hj⟩ ↦ hg
      ((Nat.dvd_add_right ((Nat.gcd_dvd_left d e).trans hi)).mp
        ((Nat.gcd_dvd_right d e).trans hj))
    simp [hg, hm]
    positivity

private theorem progression_product (Y Z d e h T : ℕ) (c : ℝ) (hz : Z ≤ T) :
    (∑ i ∈ range T, if i + h < T then
      progressionTest Y Z c d i * progressionTest Y Z c e (i+h) else 0) =
      (#{i ∈ Ico Y (Z-h) | d ∣ i ∧ e ∣ i+h} : ℝ) * c^2 := by
  let S := {i ∈ Ico Y (Z-h) | d ∣ i ∧ e ∣ i+h}
  have he (i : ℕ) : (if i + h < T then
      progressionTest Y Z c d i * progressionTest Y Z c e (i+h) else 0) =
      if i ∈ S then c^2 else 0 := by
    simp only [progressionTest, S, mem_filter, mem_Ico]
    split_ifs <;> first | omega | ring
  simp_rw [he]
  rw [← sum_filter, show ((range T).filter fun i ↦ i ∈ S) = S by
    ext i
    simp only [S, mem_filter, mem_range, mem_Ico]
    omega, sum_const, nsmul_eq_mul]

theorem squareErrorLaw_proof : squareErrorLaw := by
  intro n Y Z d e h c hd he hz hn
  have hp := raceLatticeLaw_proof Y Z d e h hd he hz
  have hq := raceLatticeLaw_proof Y Z e d h he hd hz
  rw [show crtDensity e d h = crtDensity d e h by
    rw [crtDensity, crtDensity, Nat.gcd_comm e d, Nat.lcm_comm e d]] at hq
  let U := (#{i ∈ Ico Y (Z-h) | d ∣ i ∧ e ∣ i+h} : ℝ)
  let V := (#{i ∈ Ico Y (Z-h) | e ∣ i ∧ d ∣ i+h} : ℝ)
  have hs : symShift (oddPrime (2*n)) (progressionTest Y Z c d) (progressionTest Y Z c e) h =
      (U * c^2 + V * c^2) / 2 := by
    rw [symShift, show U * c^2 = _ from (progression_product Y Z d e h _ c hn).symm,
      show V * c^2 = _ from (progression_product Y Z e d h _ c hn).symm, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    split <;> ring
  have hav : |(U + V) / 2 - (Z - Y : ℕ) * crtDensity d e h| ≤ 1 + (h : ℝ) := by
    rw [abs_le] at hp hq ⊢
    unfold U V
    constructor <;> linarith
  unfold squareError shellShift
  rw [hs, show (U * c^2 + V * c^2) / 2 / n -
      c^2 * (Z - Y : ℕ) / n * crtDensity d e h =
      c^2 * ((U + V) / 2 - (Z - Y : ℕ) * crtDensity d e h) / n by ring,
    abs_div, abs_mul, abs_of_nonneg (sq_nonneg c),
    abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hav (sq_nonneg _))
    (Nat.cast_nonneg _)

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.squareErrorLaw_proof
