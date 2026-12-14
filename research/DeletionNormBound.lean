/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionInverseDegree
import research.DeletionSeparation

/-! # Combining denominator and polynomial estimates at each inverse approximation -/

open Polynomial NumberField Real
namespace RokickiConstant.SparseDeletion

private theorem transfer {e H m : ℕ} {P : ℤ[X]} {x : ℝ}
    (hH : 1 ≤ (H : ℝ)) (hp : P.natDegree ≤ e) (hc : ∀ i, |P.coeff i| ≤ (H : ℤ))
    (hx : |x| ≤ 3) (he : |x-rokickiConstant| ≤ 4 / 2^m) :
    |P.eval₂ (Int.castRingHom ℝ) x| ≤ ((e+1 : ℝ)*e*3^e*4+1)*H*
      (|P.eval₂ (Int.castRingHom ℝ) rokickiConstant| + 1 / 2^m) := by
  have hr : |rokickiConstant| ≤ 3 := by
    rw [abs_of_nonneg rokickiConstant_mem_Icc.1]
    linarith [rokickiConstant_mem_Icc.2]
  have hl := (evaluation_difference hp hc hx hr).trans
    (mul_le_mul_of_nonneg_left he (by positivity))
  let y := |P.eval₂ (Int.castRingHom ℝ) rokickiConstant|
  let c := (e+1 : ℝ)*e*3^e*4
  have hu : 1 ≤ (c+1)*H := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (by unfold c; positivity)) hH
  have h := sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hl)
  refine h.trans ?_
  change _ ≤ (c+1)*H*(y + 1 / 2^m)
  rw [mul_add, add_comm (_ * y) _]
  refine add_le_add ?_ (le_mul_of_one_le_left (abs_nonneg _) hu)
  calc
    _ = c*H*(1 / 2^m) := by unfold c; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
      (by positivity)

theorem inverse_bound {K : Type} [Field K] [NumberField K] (σ : K →+* ℝ)
    {b d e H : ℕ} {P : ℤ[X]} (a : ℕ → Prop) {z : K}
    (hz : σ z = primeReading (selector a)) (hb : 0 < b) (hi : IsIntegral ℤ ((b : K)*z))
    (hd : 0 < d) (hr : Module.finrank ℚ K = d)
    (he : e < (minpoly ℚ (primeReading (selector a))).natDegree)
    (hH : 1 ≤ (H : ℝ)) (hn : P ≠ 0) (hp : P.natDegree ≤ e)
    (hc : ∀ i, |P.coeff i| ≤ (H : ℤ)) (k : ℕ) :
    1 ≤ ((b : ℝ)^(e*d) * ((e+1 : ℝ)*(house z+4)^e)^(d-1) *
      ((e+1 : ℝ)*e*3^e*4+1)) * (H : ℝ)^d * 2^((2*e*d)*scaleIndex k) *
      (|P.eval₂ (Int.castRingHom ℝ) rokickiConstant| + 1 / 2^scaleIndex (k+1)) := by
  obtain ⟨u, hu⟩ := inverse_approximation a k
  let t : ℕ := 2^scaleIndex k
  let s : ℕ := 2^(scaleIndex k + (k+1))
  have ht : 0 < t := by unfold t; positivity
  have hs : 0 < s := by unfold s; positivity
  have hts : t ≤ s := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  let x := ((t : K)*z-u)/s
  have hx : σ x = ((t : ℝ) * primeReading (selector a) - u)/s := by simp [x, hz]
  have hu' : |σ x - rokickiConstant| ≤ 4 / 2^scaleIndex (k+1) ∧
      |σ x| ≤ 3 ∧ |(u : ℝ)| ≤ 4*s := by simpa [hx, t, s] using hu
  have hA : 1 ≤ house z + 4 := by linarith [house_nonneg z]
  have hm := norm_separation σ hd hr (Nat.mul_pos hb hs) hp hc
    (inverse_integral (t := t) hs u hi) hA (inverse_house hs hts hu'.2.2 z)
    (show P.eval₂ (Int.castRingHom ℝ) (σ x) ≠ 0 by
      rw [hx]; exact low_degree_nonzero u hs ht hn (hp.trans_lt he))
  have hr' : ((b*s : ℕ) : ℝ)^(e*d) ≤ (b : ℝ)^(e*d) * 2^((2*e*d)*scaleIndex k) := by
    simp only [s, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow, ← pow_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_right₀ (by norm_num)
    rw [show 2*e*d*scaleIndex k = (scaleIndex k + scaleIndex k)*(e*d) by ring]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left
      (Nat.succ_le_succ (pairSlot_rapid.1.id_le k)) _)
  have hpos := house_nonneg z
  refine hm.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr' (by positivity))
      (by positivity)) (transfer hH hp hc hu'.2.1 hu'.1) (abs_nonneg _) (by positivity)).trans_eq ?_)
  conv_rhs => rw [show (H : ℝ)^d = (H : ℝ)^(d-1)*H by rw [← pow_succ, Nat.sub_add_cancel hd]]
  ring

end RokickiConstant.SparseDeletion
