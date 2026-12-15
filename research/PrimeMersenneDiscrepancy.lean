/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeMersenneWeightTargets
import research.PrimeSwitchUniformBudget
import research.StammerDiscrepancyTargets

/-! # Retaining the full signed excess in the finite switch estimate -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

private theorem lead_as_excess (j : ℕ) : lead j = -excess 0 j := by
  have he (i : ℕ) : raceSign i = 1 - 2*(rokickiDigit i : ℝ) := by
    unfold raceSign rokickiDigit oddPrime
    split <;> norm_num
  simp only [lead,excess,zero_add,he,sum_sub_distrib,sum_const,card_range,
    nsmul_eq_mul,mul_one,← mul_sum]
  ring

theorem full_excess {P W m : ℕ} {μ E : ℝ} {f : ℕ → ℝ}
    (hf : budget m P μ f) (hμ : (P:ℝ)*μ = P-2*W)
    (he : ∀ j ≤ 2*m, |excess 0 j| ≤ E) :
    |(P:ℝ) - 2*W| * m ≤ 2*P*E + 4*(P:ℝ)^2 + P*∑ i ∈ Ico m (2*m), f i := by
  have hz := hf.2.2 m (2*m) le_rfl (by omega) le_rfl
  rw [sum_sub_distrib,sum_const,Nat.card_Ico,show 2*m-m=m by omega,nsmul_eq_mul,
    sum_Ico_eq_sub raceSign (by omega)] at hz
  change |lead (2*m)-lead m - m*μ| ≤ _ at hz
  rw [lead_as_excess,lead_as_excess,abs_le] at hz
  have h₁ := abs_le.mp (he m (by omega))
  have h₂ := abs_le.mp (he (2*m) le_rfl)
  have ht : |(m:ℝ)*μ| ≤ 2*E + 4*P + ∑ i ∈ Ico m (2*m), f i := by
    rw [abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hz.1,hz.2]
  rw [← hμ,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at ht
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) P)]

theorem absorb_excess {P W m C : ℕ} {μ E : ℝ} {f : ℕ → ℝ}
    (hp : 0 < P) (hf : budget m P μ f) (hμ : (P:ℝ)*μ = P-2*W)
    (he : ∀ j ≤ 2*m, |excess 0 j| ≤ E)
    (hu : ∑ i ∈ Ico m (2*m), f i ≤ 12*(P:ℝ)*((C:ℝ)+P+1))
    (herr : 2*P*E+28*(P:ℝ)^3 ≤ (m:ℝ)/2) :
    |(P:ℝ)-2*W| * m ≤ 24*(P:ℝ)^2*C := by
  by_cases hz : P=2*W
  · have hv : (P:ℝ) = 2*W := by exact_mod_cast hz
    rw [hv,sub_self,abs_zero,zero_mul]
    positivity
  have hn : 1 ≤ |(P:ℝ)-2*W| := by
    exact_mod_cast Int.one_le_abs (by omega : (P:ℤ)-2*W ≠ 0)
  have hs : 1 ≤ (P:ℝ) := by exact_mod_cast hp
  linarith only [full_excess hf hμ he,herr,
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) P),
    mul_le_mul_of_nonneg_left hs (sq_nonneg (P:ℝ)),
    mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) m)]

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.absorb_excess
