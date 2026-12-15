/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeTemplateCharge

/-! # A near-linear bound for the cost of small centered discrepancy -/

open Filter Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Template
open Band

theorem budgetLaw_of_even (hb : lagProgressions) (he : ∀ r, 2 ≤ r → evenInput r) :
    budgetLaw := by
  intro ε hε
  obtain ⟨r,hr⟩ := exists_nat_gt (2+1/ε)
  have hr₀ : 2 ≤ r := by
    exact_mod_cast (show (2:ℝ) ≤ r by linarith [show 0 < 1/ε by positivity])
  have hε' : 2*(r:ℝ) ≤ (1+ε)*(2*r-1) := by
    have h := (div_le_iff₀ hε).mp (show 1/ε ≤ 2*(r:ℝ)-1 by linarith)
    linarith
  obtain ⟨V,hV,hs⟩ := hb
  obtain ⟨B,_,κ,C,hk,_,hu⟩ := he r hr₀
  let K := max 1 (24*C/κ)
  have hk₁ : 1 ≤ K := le_max_left _ _
  have hk₂ : 24*C ≤ K*κ := (div_le_iff₀ hk).mp (le_max_right _ _)
  have hK : 0 < K := zero_lt_one.trans_le hk₁
  let c := κ / (8*K*4^(1+ε))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c/4,by positivity,fun A _ ↦ ?_⟩
  let b := ⌈max A (A*(1+ε))⌉₊
  have hz := ((hs b).const_mul 4).add ((log_power_small (b+b)).const_mul 8)
  simp only [mul_zero,add_zero] at hz
  filter_upwards [hu (b+1),hV,log_top.eventually_ge_atTop 4,cutoff_top.eventually_ge_atTop 4,
    hz.eventually_le_const hc,eventually_gt_atTop 0] with n hn hv hl hR ht hn₀ P hp hP m f h
  have hl₁ : 1 ≤ log n := by linarith
  have hv₀ : 0 ≤ V n := by
    obtain ⟨E,hE,_,h'⟩ := hv
    exact (sum_nonneg fun _ _ ↦ hE _).trans h'
  have hp₁ : (P:ℝ) ≤ (log n)^b := hP.trans (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl₁ ((le_max_left _ _).trans (Nat.le_ceil _)))
  have hp₂ : (P:ℝ)^(1+ε) ≤ (log n)^b := by
    refine (Real.rpow_le_rpow (by positivity) hP (by positivity : 0 ≤ 1+ε)).trans ?_
    rw [← Real.rpow_mul (by linarith : 0 ≤ log n),← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl₁ ((le_max_right _ _).trans (Nat.le_ceil _))
  have hp₃ : ((4*P:ℕ):ℝ) ≤ (log n)^(b+1) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,pow_succ']
    exact mul_le_mul hl hp₁ (Nat.cast_nonneg _) (by linarith)
  obtain ⟨hh,hw,ht',hm⟩ := hn (4*P) (by omega) hp₃
  have hq := lower h _ hr₀ hp hk hk₁ hk₂ hε' hh hw ht' hm
  change c*n ≤ _ at hq
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ (by positivity),pow_add] at ht
  have hs' : 4*((P:ℝ)^(1+ε)*V n) + 8*((P:ℝ)^(1+ε)*P) ≤ c*n := by
    refine le_trans ?_ ht
    gcongr
  linarith only [hq,hs',mul_le_mul_of_nonneg_left (mean_penalty h hR hv)
    (by positivity : 0 ≤ (P:ℝ)^(1+ε))]

end RokickiConstant.MarkedMoments.Lag.Template

#print axioms RokickiConstant.MarkedMoments.Lag.Template.budgetLaw_of_even
