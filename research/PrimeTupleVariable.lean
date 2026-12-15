/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeTupleConstant
import research.PrimeMovingTuple

/-! # Explicit normalization without fixing the dimension -/

open Finset Real
namespace RokickiConstant.PrimeTupleSelberg
open PNT

private theorem variable_main {M x G : ℝ} {r : ℕ} (hr : 1 ≤ (r:ℝ))
    (hx : 0 < x) (hm : 0 < M) (hM : log M ≤ 21*(r:ℝ)^5)
    (hG : 0 < G) (h : (x/(8*r)/M)^r/2 ≤ G) :
    x^r / G ≤ 2*exp (84*(r:ℝ)^6) := by
  have ht : (8*r*M)^r ≤ exp (84*(r:ℝ)^6) := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_pow,log_mul (by positivity) hm.ne']
    have hu : log (8*(r:ℝ)) ≤ 8*(r:ℝ)^5 := by
      linarith only [log_le_sub_one_of_pos (show 0 < 8*(r:ℝ) by positivity),
        pow_le_pow_right₀ hr (show 1 ≤ (5:ℕ) by decide)]
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hu hM) (Nat.cast_nonneg r : (0:ℝ) ≤ r),
      pow_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r) 6]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num))
  rw [div_le_iff₀ hG]
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp h)
    (show 0 ≤ (8*r*M)^r by positivity)
  rw [← mul_pow,show x/(8*r)/M*(8*r*M)=x by field_simp] at hh
  exact hh.trans_eq (by ring)

private theorem variable_loss {r : ℕ} {x z : ℝ}
    (hx : 0 < x) (hr : 1 ≤ (r:ℝ)) (hn : r*log x ≤ x/2)
    (hz : 0 ≤ z) (hb : z ≤ 2*exp (21*(r:ℝ)^6+x/8)) :
    (z+z^4)*x^r + 2*exp (84*(r:ℝ)^6)*exp x ≤ exp (128*(r:ℝ)^6)*exp x := by
  have ha : x^r ≤ exp (x/2) := (log_le_iff_le_exp (by positivity)).mp (by rw [log_pow]; exact hn)
  have he : z+z^4 ≤ 18*exp (84*(r:ℝ)^6+x/2) := by
    have hu := pow_le_pow_left₀ hz hb 4
    rw [mul_pow,← exp_nat_mul,show ↑(4:ℕ)*(21*(r:ℝ)^6+x/8)=84*(r:ℝ)^6+x/2 by push_cast; ring] at hu
    have hv := exp_le_exp.mpr (show 21*(r:ℝ)^6+x/8 ≤ 84*(r:ℝ)^6+x/2 by
      linarith [pow_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r) 6])
    linarith only [hv,hu,hb]
  have hq := mul_le_mul he ha (by positivity) (by positivity)
  rw [mul_assoc,← exp_add,show 84*(r:ℝ)^6+x/2+x/2=84*(r:ℝ)^6+x by ring,exp_add] at hq
  have ht : 20 * exp (84*(r:ℝ)^6) ≤ exp (128*(r:ℝ)^6) := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_mul (by norm_num) (by positivity),log_exp]
    linarith only [log_le_sub_one_of_pos (show (0:ℝ)<20 by norm_num),
      one_le_pow₀ hr (n := 6)]
  linarith only [hq,mul_le_mul_of_nonneg_right ht (exp_pos x).le]

theorem variableDimensionLaw_proof : variableDimensionLaw := by
  intro X r hX hr hn T hc
  let x := log X
  let M := Nat.factorial (2*r^2+r^4)
  have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hM : log M ≤ 21*(r:ℝ)^5 := variable_modulus hr
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hx : 0 < x := log_pos (by exact_mod_cast hX : 1 < (X:ℝ))
  let t := x/(8*r)
  let N := ⌊exp t⌋₊
  have ht : 0 < t := by unfold t; positivity
  have hN : 0 < N := Nat.le_floor (by simpa using one_le_exp_iff.mpr ht.le)
  obtain ⟨G,hg,hd,hb⟩ := variable_tuple_bound X N hN hr T hc
  have hl : t ≤ log ((N:ℝ)+1) :=
    (le_log_iff_exp_le (by positivity)).mpr (Nat.lt_floor_add_one _).le
  have hu := variable_main hr' hx hm hM (zero_lt_one.trans_le hg)
    ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right hl hm.le) r) (by positivity)).trans hd)
  let z := (((M*N)^r:ℕ):ℝ)+1
  have hz : z ≤ 2*exp (21*(r:ℝ)^6+x/8) := by
    have h₁ : ((M:ℝ)*N)^r ≤ exp (21*(r:ℝ)^6+x/8) := by
      apply (log_le_iff_le_exp (by positivity)).mp
      rw [log_pow,log_mul hm.ne' (by positivity),mul_add]
      have hn' : log N ≤ t := (log_le_iff_le_exp (by positivity)).mpr
        (Nat.floor_le (exp_pos _).le)
      have he : (r:ℝ)*t=x/8 := by unfold t; field_simp
      linarith only [he,mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg r : (0:ℝ) ≤ r),
        mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
    unfold z
    push_cast
    linarith only [h₁,one_le_exp_iff.mpr (show 0 ≤ 21*(r:ℝ)^6+x/8 by positivity)]
  have hv := variable_loss hx hr' hn (by unfold z; positivity : 0 ≤ z) hz
  rw [show exp x = X from exp_log (by positivity)] at hv
  have hw : 0 < ∏ d ∈ differences T, tripleLoss d :=
    prod_pos fun _ he ↦ zero_lt_one.trans_le (one_le_tripleLoss (difference_pos he))
  rw [← div_le_iff₀ hw, mul_div_right_comm]
  change _ / _ ≤ z + X/G + z^4 at hb
  refine (mul_le_mul_of_nonneg_right hb (pow_nonneg hx.le r)).trans (le_trans ?_ hv)
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg X : (0:ℝ) ≤ X),
    show (X:ℝ)/G*x^r=X*(x^r/G) by ring]

end RokickiConstant.PrimeTupleSelberg
