/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.ShiftBandTargets

/-! # Excluding all but three candidates by the signed determinant -/

namespace RokickiConstant.MixedPower

private theorem band_error {b q a u σ y : ℝ} (hb : 0 < b) (hq : 0 < q)
    (hs : |σ| = 1) (he : q^2 * |y - u/q| ≤ 1) :
    |q * (σ * (b*u - a*q) - q * (σ * (b*y - a)))| ≤ b := by
  rw [show q * (σ * (b*u - a*q) - q * (σ * (b*y - a))) =
      -(σ*b*(q^2*(y-u/q))) by field_simp; ring,
    abs_neg, abs_mul, abs_mul, hs, abs_of_pos hb, one_mul, abs_mul,
    abs_of_nonneg (sq_nonneg q)]
  exact mul_le_of_le_one_right hb.le he

private theorem band_index {b q d z : ℝ} {j : ℤ} (hb : 0 < b) (hq : b ≤ q)
    (hd : q < d) (hz : 0 < z) (ht : z*d < 1)
    (he : |q * ((j:ℝ) - q*z)| ≤ b) : j = 0 ∨ j = 1 := by
  have hq₀ := hb.trans_le hq
  have h₁ : 0 < q*z := by positivity
  have h₂ : q*z < 1 := (mul_lt_mul_of_pos_right hd hz).trans (by linarith)
  have h₃ : |(j:ℝ) - q*z| ≤ 1 := by
    rw [abs_mul,abs_of_pos hq₀] at he
    exact le_of_mul_le_mul_left (by simpa using he.trans hq) hq₀
  rw [abs_le] at h₃
  have : -1 < j ∧ j < 2 := by exact_mod_cast (show (-1:ℝ) < j ∧ (j:ℝ) < 2 by constructor <;> linarith)
  omega

private theorem last_steps {b q d k : ℤ} {z : ℝ} (hb : 0 < b) (hq : b ≤ q)
    (hd : q < d) (ht : z*d < 1) (he : |(q:ℝ) * (1 - q*z)| ≤ b)
    (hk : d - q = k*b) : 1 ≤ k ∧ (k = 1 ∨ q < 2*b) := by
  have hq₀ : (0:ℝ) < q := by exact_mod_cast (hb.trans_le hq)
  have hd₀ : (0:ℝ) < d := by exact_mod_cast (hb.trans_le hq).trans hd
  have ht' := mul_lt_mul_of_pos_left ht (sq_pos_of_pos hq₀)
  have he' := mul_le_mul_of_nonneg_right (abs_le.mp he).2 hd₀.le
  have hlt : q * (d-q) < b*d := by
    exact_mod_cast (show (q:ℝ) * (d-q) < b*d by linarith only [ht',he'])
  rw [hk, ← mul_assoc, mul_comm b d] at hlt
  have hx := lt_of_mul_lt_mul_right hlt hb.le
  have hk₀ : 1 ≤ k := by nlinarith
  by_cases h : k = 1
  · exact ⟨hk₀,Or.inl h⟩
  refine ⟨hk₀,Or.inr ?_⟩
  by_contra! h'
  nlinarith [mul_nonneg (show 0 ≤ k-2 by omega) (show 0 ≤ q-b by omega)]

theorem shiftBandLaw_proof : shiftBandLaw := by
  intro y a b c d u q hb hq hd hc σ hs hz ht he
  let j := σ * (b*u - a*q)
  let z := (σ:ℝ) * (b*y - a)
  have hσ : |(σ:ℝ)| = 1 := by rcases sq_eq_one_iff.mp hs with h|h <;> norm_num [h]
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hq' : (b:ℝ) ≤ q := by exact_mod_cast hq
  have herr : |(q:ℝ) * ((j:ℝ) - q*z)| ≤ b := by
    simpa only [j,z,Int.cast_mul,Int.cast_sub] using
      band_error (a := a) hb' (hb'.trans_le hq') hσ he
  rcases band_index hb' hq' (by exact_mod_cast hd : (q:ℝ) < d) hz ht herr with h|h
  · have hbu : b*u = a*q := sub_eq_zero.mp <| (mul_eq_zero.mp h).resolve_left
      (by intro h₀; rw [h₀] at hs; norm_num at hs)
    have hdv := hc.symm.dvd_of_dvd_mul_right (show q ∣ b*u by rw [hbu]; exact dvd_mul_left _ _)
    have heq := le_antisymm (Int.le_of_dvd hb hdv) hq
    left
    exact ⟨mul_left_cancel₀ hb.ne' (by rw [hbu,heq,mul_comm]),heq⟩
  let k := σ * (d*u - c*q)
  have hx : d - q = k*b := by
    change σ * (b*u - a*q) = 1 at h
    unfold k
    unfold σ at *
    linear_combination -d*h + q*hs
  have hy : u = c - k*a := by
    change σ * (b*u - a*q) = 1 at h
    unfold k
    unfold σ at *
    linear_combination c*h - u*hs
  rw [h,Int.cast_one] at herr
  obtain ⟨hk,hl⟩ := last_steps hb hq hd ht herr hx
  exact Or.inr ⟨k,hk,hy,by omega,hl⟩

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.shiftBandLaw_proof
