/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchUniformBiasTargets
import research.PrimeSwitchUniformBudget
import research.PrimeTemplateMean

/-! # An exact quadratic loss when the common sign mean is nonzero -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

private theorem mean_cost {n P W : ℕ} {μ V : ℝ} {f : ℕ → ℝ}
    (hb : budget n P μ f)
    (hv : primeMeanError (cutoff n) 1 (oddPrime n) (oddPrime (2*n)) V)
    (hr : 4 ≤ cutoff n) (he : (P:ℝ)*μ = P-2*W) (hne : 2*W ≠ P) :
    (n:ℝ) ≤ P*(∑ i ∈ Ico n (2*n), f i) + 2*P*V + 4*(P:ℝ)^2 := by
  have hu := mean_penalty hb hr hv
  rw [sum_add_distrib,sum_const,Nat.card_Ico,show 2*n-n=n by omega,nsmul_eq_mul] at hu
  have hμ : 1 ≤ (P:ℝ)*|μ| := by
    rw [← abs_of_nonneg (Nat.cast_nonneg P : (0:ℝ) ≤ P),← abs_mul,he]
    have h : (P:ℤ)-2*W ≠ 0 := by omega
    exact_mod_cast Int.one_le_abs h
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) P),
    mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg (α := ℝ) n)]

theorem biasedLaw_of_progressions (hs : lagProgressions) : biasedLaw := by
  obtain ⟨V,hV,hs⟩ := hs
  refine ⟨1/24,by norm_num,fun A _ ↦ ?_⟩
  let b := ⌈A⌉₊
  have hz := ((hs b).const_mul 2).add ((log_power_small (b+b+b)).const_mul 28)
  simp only [mul_zero,add_zero] at hz
  filter_upwards [hV,cutoff_top.eventually_ge_atTop 4,hz.eventually_le_const
    (by norm_num : (0:ℝ)<1/2),log_top.eventually_ge_atTop 1,eventually_gt_atTop 0]
    with n hv hr he hl hn P hp hP M D h B hM hD hh hh' hB hB' hd u hu hw hne y hy a ha
  obtain ⟨μ,f,hf,hμ,hf'⟩ :=
    uniformBudgetLaw_proof n P M D h B hp hM hD hh hh' hB hB' hd u hu hw y hy a ha
  have hv₀ : 0 ≤ V n := by
    obtain ⟨E,hE,_,h'⟩ := hv
    exact (sum_nonneg fun _ _ ↦ hE _).trans h'
  have hq := mean_cost hf hv hr hμ hne
  have ht : (P:ℝ) ≤ (log n)^b := hP.trans (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil _))
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ (by positivity),pow_add,pow_add] at he
  have hs' : 2*((P:ℝ)*V n) + 28*(P*P*(P:ℝ)) ≤ 1/2*n := by
    refine le_trans ?_ he
    gcongr
  have hp' : 1 ≤ (P:ℝ) := by exact_mod_cast hp
  linarith only [hs',hq,mul_le_mul_of_nonneg_left hf' (Nat.cast_nonneg (α := ℝ) P),
    mul_le_mul_of_nonneg_left hp' (sq_nonneg (P:ℝ))]

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.biasedLaw_of_progressions
