/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitPeakPhase
import research.DigitFourier

/-! # Adjacent ones give a uniform loss near the negative real axis -/

open Filter Topology Real Finset
namespace RokickiConstant.Peak

private theorem term {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    {w : ℂ} (hw : ‖w‖ = r) (n : ℕ) :
    ‖bitSign (n+1)*w^(n+1+1) - w*(bitSign n*w^(n+1))‖ ≤
      2*r^2*r^n - 2*(r^3*(lagDigit 1 n*(r^2)^n)) := by
  rw [show bitSign (n+1)*w^(n+1+1) - w*(bitSign n*w^(n+1)) =
    (bitSign (n+1) - bitSign n)*w^(n+2) by ring, norm_mul,norm_pow,hw,pow_add]
  by_cases h : lagDigit 1 n = 0
  · have ha : ‖bitSign (n+1)‖ = 1 := by rcases sign_cases (n+1) with e|e <;> simp [e]
    have hb : ‖bitSign n‖ = 1 := by rcases sign_cases n with e|e <;> simp [e]
    rw [h,zero_mul,mul_zero,mul_zero,sub_zero]
    exact (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans_eq
      (by rw [ha,hb]; ring)
  · have h₁ : rokickiDigit n = 1 := (bit_cases n).resolve_left fun e ↦ h (by simp [lagDigit,e])
    have h₂ : rokickiDigit (n+1) = 1 :=
      (bit_cases (n+1)).resolve_left fun e ↦ h (by simp [lagDigit,e])
    have hl : lagDigit 1 n = 1 := by simp [lagDigit,h₁,h₂]
    rw [hl,show bitSign (n+1) = bitSign n by rw [bitSign,bitSign,h₁,h₂],sub_self,norm_zero,
      zero_mul,one_mul,sub_nonneg,← mul_assoc]
    exact mul_le_mul (by nlinarith [mul_le_of_le_one_right (sq_nonneg r) hr'.le] :
      2*r^3 ≤ 2*r^2) (pow_le_pow_left₀ (sq_nonneg r) (by nlinarith : r^2 ≤ r) n)
        (by positivity) (by positivity)

theorem adjacent_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖1-r*z‖ * ‖G (r*z)‖ ≤ r + 2*r^2/(1-r) - 2*(energyMode r 1).re := by
  let w := (r:ℂ)*z
  have hw : ‖w‖ = r := radial hr hz
  have hg := G_sum (hw.trans_lt hr')
  have hs := ((hasSum_nat_add_iff' 1).mpr hg).sub (hg.mul_left w)
  have ht := ((hasSum_geometric_of_lt_one hr hr').mul_left (2*r^2)).sub
    (((lag_summable (sq_nonneg r) (pow_lt_one₀ hr hr' (by decide : (2:ℕ) ≠ 0)) 1).hasSum.mul_left
      (r^3)).mul_left 2)
  have he := hs.norm_le_of_bounded ht (term hr hr' hw)
  rw [sum_range_one,zero_add,pow_one] at he
  have h₀ : ‖bitSign 0*w‖ = r := by
    rw [norm_mul,hw]
    rcases sign_cases 0 with e|e <;> simp [e]
  rw [digitFourierLaw_proof 1 r hr hr',Complex.ofReal_re,← norm_mul]
  change ‖(1-w)*G w‖ ≤ _
  rw [show (1-w)*G w = bitSign 0*w + (G w - bitSign 0*w - w*G w) by ring]
  apply (norm_add_le _ _).trans
  rw [h₀,div_eq_mul_inv,add_sub_assoc]
  exact add_le_add le_rfl he

end RokickiConstant.Peak

#print axioms RokickiConstant.Peak.phase_bound
#print axioms RokickiConstant.Peak.adjacent_bound
