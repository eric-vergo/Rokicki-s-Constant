/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitPeakTargets

/-! # Bounding a signed peak by the second harmonic -/

open Filter Topology Real
namespace RokickiConstant.Peak
noncomputable section

def G (w : ℂ) : ℂ := w/(1-w) - 2*digitSeries w

def bitSign (n : ℕ) : ℂ := 1 - 2*(rokickiDigit n : ℂ)

theorem bit_cases (n : ℕ) : rokickiDigit n = 0 ∨ rokickiDigit n = 1 := by
  have := rokickiDigit_le_one n
  omega

theorem sign_cases (n : ℕ) : bitSign n = 1 ∨ bitSign n = -1 := by
  rcases bit_cases n with h|h <;> norm_num [bitSign,h]

theorem radial {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : ‖z‖ = 1) : ‖r*z‖ = r := by
  rw [norm_mul,hz,mul_one,Complex.norm_real,Real.norm_of_nonneg hr]

theorem G_sum {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ bitSign n * w^(n+1)) (G w) := by
  have hg := (hasSum_geometric_of_norm_lt_one hw).mul_left w
  have hd := ((summable_digitSeries_iff w).mpr hw).hasSum.mul_left 2
  have he (n : ℕ) : bitSign n * w^(n+1) =
      w*w^n - 2*((rokickiDigit n : ℂ)*w^(n+1)) := by
    unfold bitSign
    rw [pow_succ]
    ring
  simp_rw [he]
  unfold G digitSeries
  rw [div_eq_mul_inv]
  exact hg.sub hd

private theorem projection {v : ℂ} (hv : ‖v‖ = 1) :
    4*v.re ≤ 3 + (v^2).re := by
  have h := Complex.sq_norm_sub_sq_re v
  rw [hv] at h
  rw [sq,Complex.mul_re]
  nlinarith [sq_nonneg (v.re - 1)]

private theorem term {r : ℝ} (hr : 0 ≤ r) {z c : ℂ}
    (hz : ‖z‖ = 1) (hc : ‖c‖ = 1) (n : ℕ) :
    4*(c*(bitSign n*(r*z)^(n+1))).re ≤
      3*r^(n+1) + (c^2*(r*z^2)^(n+1)).re := by
  let v := c * (bitSign n * z^(n+1))
  have hs : ‖bitSign n‖ = 1 := by rcases sign_cases n with h|h <;> simp [h]
  have hv : ‖v‖ = 1 := by simp [v,norm_pow,hc,hs,hz]
  have e : c*(bitSign n*(r*z)^(n+1)) = (↑(r^(n+1)) : ℂ)*v := by
    unfold v
    push_cast
    ring
  have f : c^2*(r*z^2)^(n+1) = (↑(r^(n+1)) : ℂ)*v^2 := by
    unfold v
    push_cast
    rcases sign_cases n with h|h <;> rw [h] <;> ring
  rw [e,f]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  nlinarith [mul_le_mul_of_nonneg_left (projection hv) (pow_nonneg hr (n+1))]

theorem phase_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    4 * ‖G (r*z)‖ ≤ 3 * (r/(1-r)) + r/‖1-r*z^2‖ := by
  obtain ⟨c,hc,he⟩ := Complex.exists_norm_eq_mul_self (G (r*z))
  have h₂ := radial hr (show ‖z^2‖ = 1 by rw [norm_pow,hz,one_pow])
  have ha := (Complex.hasSum_re ((G_sum ((radial hr hz).trans_lt hr')).mul_left c)).mul_left 4
  have hb := ((hasSum_geometric_of_lt_one hr hr').mul_left r).mul_left 3
  have hd := Complex.hasSum_re (((hasSum_geometric_of_norm_lt_one (h₂.trans_lt hr')).mul_left
    ((r:ℂ)*z^2)).mul_left (c^2))
  have h := hasSum_le (fun n ↦ by simpa only [pow_succ',mul_assoc] using term hr hz hc n)
    ha (hb.add hd)
  rw [← he, Complex.ofReal_re, ← div_eq_mul_inv] at h
  refine h.trans (add_le_add le_rfl ?_)
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_pow,hc,one_pow,one_mul,← div_eq_mul_inv,norm_div,h₂]

end
end RokickiConstant.Peak
