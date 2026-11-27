/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import RokickiConstant.General.MahlerTest
import RokickiConstant.General.Decoding

/-!
# Rational approximation bounds from consecutive convergents

For neighboring fractions with determinant of absolute value one, a point in their
continued-fraction cylinder has an explicit lower bound on its distance from each rational
with smaller denominator. An integer growth bound converts this into a power-law estimate.
The first 26 prime digits suffice to apply it to Rokicki's constant for denominators in
`[247, 1749)`.
-/

namespace RokickiConstant

private lemma opposite_coordinates {q s u v : ℤ} (hq : 0 < q) (hs : 0 < s)
    (hlo : 0 < q * u + s * v) (hhi : q * u + s * v < s) :
    (1 ≤ u ∧ v ≤ 0) ∨ (u ≤ -1 ∧ 0 ≤ v) := by
  by_cases hv : 0 < v
  · right
    refine ⟨?_, hv.le⟩
    by_contra! hu
    have h1 : s ≤ s * v := by
      simpa using mul_le_mul_of_nonneg_left (by omega : 1 ≤ v) hs.le
    have h2 := mul_nonneg hq.le (by omega : 0 ≤ u)
    omega
  · left
    refine ⟨?_, by omega⟩
    by_contra! hu
    have h1 := mul_nonpos_of_nonneg_of_nonpos hq.le (by omega : u ≤ 0)
    have h2 := mul_nonpos_of_nonneg_of_nonpos hs.le (by omega : v ≤ 0)
    omega

/-- A cylinder with adjacent denominators `q,s` bounds the scaled error at every `0 < Q < s`. -/
theorem farey_cylinder_bound (p q r s A Q : ℤ) (t : ℝ)
    (hdet : |p * s - q * r| = 1) (hq : 0 < q) (hQ : 0 < Q) (hQs : Q < s)
    (ht : 1 < t) :
    1 / ((q + s : ℤ) : ℝ) <
      |(Q : ℝ) * ((p + r * t) / (q + s * t)) - A| := by
  let d := p * s - q * r
  let u := d * (A * s - Q * r)
  let v := d * (p * Q - A * q)
  have hd : |d| = 1 := hdet
  have hdd : d * d = 1 := by
    rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hd with h | h <;> rw [h] <;> decide
  have hid : q * u + s * v = Q := calc
    _ = (d * d) * Q := by dsimp [u, v, d]; ring
    _ = Q := by rw [hdd, one_mul]
  have hs := hQ.trans hQs
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have htr : 0 < t := by linarith
  have hden : 0 < (q : ℝ) + s * t := by positivity
  have hnum : t ≤ |(v : ℝ) - (u : ℝ) * t| := by
    obtain ⟨hu, hv⟩ | ⟨hu, hv⟩ :=
      opposite_coordinates hq hs (hid ▸ hQ) (hid ▸ hQs)
    · have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
      have hv' : (v : ℝ) ≤ 0 := by exact_mod_cast hv
      have := mul_le_mul_of_nonneg_right hu' htr.le
      exact le_trans (by linarith) (neg_le_abs _)
    · have hu' : (u : ℝ) ≤ -1 := by exact_mod_cast hu
      have hv' : (0 : ℝ) ≤ v := by exact_mod_cast hv
      have := mul_le_mul_of_nonneg_right hu' htr.le
      exact le_trans (by linarith) (le_abs_self _)
  have hvr : (v : ℝ) - u * t =
      (d : ℝ) * (Q * (p + r * t) - A * (q + s * t)) := by
    dsimp [u, v]
    push_cast
    ring
  have hdr : |(d : ℝ)| = 1 := by exact_mod_cast hd
  push_cast
  calc
    1 / ((q : ℝ) + s) < t / (q + s * t) := by
      apply (div_lt_div_iff₀ (by positivity) hden).2
      nlinarith [mul_pos hqr (sub_pos.mpr ht)]
    _ ≤ |(v : ℝ) - u * t| / (q + s * t) := by gcongr
    _ = _ := by
      have he : (Q : ℝ) * ((p + r * t) / (q + s * t)) - A =
          (Q * (p + r * t) - A * (q + s * t)) / (q + s * t) := by
        field_simp
      rw [he, hvr, abs_mul, hdr, one_mul, abs_div, abs_of_pos hden]

/-- Convert an integral growth certificate into a bound for every numerator at Q. -/
theorem farey_exclusion_of_growth (p q r s A Q B : ℤ) (t : ℝ) (T : ℕ)
    (hdet : |p * s - q * r| = 1) (hq : 0 < q) (hqQ : q ≤ Q) (hQs : Q < s)
    (ht : 1 < t) (hT : 0 < T) (hB : 0 < B) (hscale : q + s ≤ B * q) (hpow : B ^ T ≤ q) :
    (Q : ℝ) ^ (-(2 + (T : ℝ)⁻¹)) <
      |(p + r * t) / (q + s * t) - (A : ℝ) / Q| := by
  let x : ℝ := (p + r * t) / (q + s * t)
  change _ < |x - A / Q|
  have hQ := hq.trans_le hqQ
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hpow' : (B : ℝ) ^ T ≤ (Q : ℝ) := by exact_mod_cast hpow.trans hqQ
  have hroot := Real.rpow_le_rpow (by positivity : 0 ≤ (B : ℝ) ^ T) hpow'
    (inv_nonneg.mpr hTr.le)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hBr.le, mul_inv_cancel₀ hTr.ne', Real.rpow_one] at hroot
  have hscale' : ((q + s : ℤ) : ℝ) ≤ (Q : ℝ) ^ (1 + (T : ℝ)⁻¹) := calc
    _ ≤ (B : ℝ) * Q := by exact_mod_cast hscale.trans (mul_le_mul_of_nonneg_left hqQ hB.le)
    _ ≤ (Q : ℝ) ^ ((T : ℝ)⁻¹) * Q := by gcongr
    _ = _ := by rw [Real.rpow_add hQr, Real.rpow_one, mul_comm]
  have hqs : (0 : ℝ) < ((q + s : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < q + s)
  have hx := farey_cylinder_bound p q r s A Q t hdet hq hQ hQs ht
  change 1 / ((q + s : ℤ) : ℝ) < |(Q : ℝ) * x - A| at hx
  have h := (one_div_le_one_div_of_le hqs hscale').trans_lt hx
  have he : |x - (A : ℝ) / Q| = |(Q : ℝ) * x - A| / Q := by
    rw [show x - (A : ℝ) / Q = (Q * x - A) / Q by field_simp, abs_div, abs_of_pos hQr]
  rw [he]
  apply lt_of_eq_of_lt _ (div_lt_div_of_pos_right h hQr)
  rw [Real.rpow_neg hQr.le, show (2 : ℝ) + (T : ℝ)⁻¹ = (1 + (T : ℝ)⁻¹) + 1 by ring,
    Real.rpow_add hQr, Real.rpow_one]
  ring

/-- Recover a complete quotient greater than one from the open continued-fraction cylinder. -/
theorem exists_tail_of_mem_cylinder {p q r s x : ℝ} (hq : 0 < q) (hs : 0 < s)
    (hx : x ∈ Set.uIoo (r / s) ((p + r) / (q + s))) :
    ∃ t : ℝ, 1 < t ∧ x = (p + r * t) / (q + s * t) := by
  have hqs := add_pos hq hs
  have hsign : 0 < ((q + s) * x - (p + r)) / (r - s * x) := by
    by_cases hc : r / s ≤ (p + r) / (q + s)
    · rw [Set.uIoo_of_le hc] at hx
      apply div_pos_of_neg_of_neg
      · linarith [(lt_div_iff₀ hqs).mp hx.2]
      · linarith [(div_lt_iff₀ hs).mp hx.1]
    · rw [Set.uIoo_of_ge (not_le.mp hc).le] at hx
      apply div_pos
      · linarith [(div_lt_iff₀ hqs).mp hx.1]
      · linarith [(lt_div_iff₀ hs).mp hx.2]
  have hne : r - s * x ≠ 0 := by intro he; simp [he] at hsign
  let t := 1 + ((q + s) * x - (p + r)) / (r - s * x)
  have ht : 1 < t := by dsimp [t]; linarith
  refine ⟨t, ht, (eq_div_iff (by positivity : q + s * t ≠ 0)).2 ?_⟩
  have he : (t - 1) * (r - s * x) = (q + s) * x - (p + r) := by
    simp [t, hne]
  linear_combination -he

private theorem prefix_twenty_six : Real.oeisA362583 26 = 47003057 := by
  unfold Real.oeisA362583
  calc
    _ = ∑ k ∈ Finset.range 26, (digitPrefix.getD (k + 1) 0).toNat * 2 ^ (26 - 1 - k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have h := digitSeriesCoeff_eq_digitPrefix (n := k + 1) (by simpa using hk)
      rw [← h]
      rfl
    _ = _ := by decide +kernel

/-- The 26-bit prime prefix excludes approximation better than `Q ^ (-7 / 3)` throughout
`247 ≤ Q < 1749`, with no coprimality requirement. -/
theorem farey_rokicki_26 (A Q : ℤ) (hQ : 247 ≤ Q) (hU : Q < 1749) :
    (Q : ℝ) ^ (-(2 + (3 : ℝ)⁻¹)) < |Real.rokickiConstant - (A : ℝ) / Q| := by
  have hx := Real.rokickiConstant_mem_Ioo 26
  rw [prefix_twenty_six] at hx
  norm_num [Set.mem_Ioo] at hx
  by_cases h : Q < 751
  · obtain ⟨t, ht, he⟩ := exists_tail_of_mem_cylinder (p := 173) (q := 247)
      (r := 526) (s := 751) (x := Real.rokickiConstant) (by norm_num) (by norm_num) (by
        norm_num [Set.uIoo, Set.mem_Ioo]; constructor <;> linarith [hx.1, hx.2])
    rw [he]
    exact farey_exclusion_of_growth 173 247 526 751 A Q 5 t 3 (by decide) (by decide)
      hQ h ht (by decide) (by decide) (by decide) (by decide)
  · obtain ⟨t, ht, he⟩ := exists_tail_of_mem_cylinder (p := 526) (q := 751)
      (r := 1225) (s := 1749) (x := Real.rokickiConstant) (by norm_num) (by norm_num) (by
        norm_num [Set.uIoo, Set.mem_Ioo]; constructor <;> linarith [hx.1, hx.2])
    rw [he]
    exact farey_exclusion_of_growth 526 751 1225 1749 A Q 5 t 3 (by decide) (by decide)
      (by omega) hU ht (by decide) (by decide) (by decide) (by decide)

end RokickiConstant
