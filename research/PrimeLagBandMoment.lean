/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandMultiplicity
import research.PrimeLagBandFew
import research.PrimeLagBandMany

/-! # Signed fourth moment over the unit residues of the capped test -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band

private theorem combine {a b c d e : ℝ} :
    |a + 6*b + 4*c + 3*d + e| ≤ |a| + 6*|b| + 4*|c| + 3*|d| + |e| := by
  have h₁ := abs_add_le a (6*b)
  have h₂ := abs_add_le (a+6*b) (4*c)
  have h₃ := abs_add_le (a+6*b+4*c) (3*d)
  have h₄ := abs_add_le (a+6*b+4*c+3*d) e
  norm_num [abs_mul] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄]

theorem anchorMomentLaw_proof : anchorMomentLaw := by
  obtain ⟨A,hA,h₁⟩ := one_anchor
  obtain ⟨B,hB,h₂⟩ := two_anchor
  obtain ⟨C,hC,k,h₃⟩ := many_anchor
  refine ⟨A+7*B+136*C,by positivity,k,fun y H hy hH ↦ ?_⟩
  let σ : Fin 4 → Fin 2 := ![0,0,0,1]
  let τ : Fin 4 → Fin 2 := ![0,0,1,1]
  have hs : Function.Surjective σ := by
    intro i
    fin_cases i
    · exact ⟨0,rfl⟩
    exact ⟨3,rfl⟩
  have ht : Function.Surjective τ := by
    intro i
    fin_cases i
    · exact ⟨0,rfl⟩
    exact ⟨3,rfl⟩
  have h31 := h₂ y H hy σ hs (fun x t ↦ signedAnchor y x x x t)
    (fun x t ↦ (anchor_abs ..).trans_eq (congrArg abs (joint_with y
      (by intro i; fin_cases i <;> rfl))))
  have h22 := h₂ y H hy τ ht (fun x t ↦ signedAnchor y x x t t)
    (fun x t ↦ (anchor_abs ..).trans_eq (congrArg abs (joint_with y
      (by intro i; fin_cases i <;> rfl))))
  obtain ⟨h211,h1111⟩ := h₃ y H hy hH
  rw [multiplicityLaw_proof _ _ (anchor_symm y)]
  refine combine.trans ?_
  have hy' : 0 ≤ log y := log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
  have hH' : 0 ≤ log H := log_nonneg (by exact_mod_cast (show 1 ≤ H by omega))
  set U := (H:ℝ)*(log y)^3
  set V := (H:ℝ)^2*(log y)^2
  set W := (H:ℝ)^2*(1+log y)*(log H)^k
  have hu : 0 ≤ U := by unfold U; positivity
  have hv : 0 ≤ V := by unfold V; positivity
  have hw : 0 ≤ W := by unfold W; positivity
  have hw' : C*(136 * (H:ℝ)^2)*(log H)^k + 6*(C*log y*(8*(H:ℝ)^2)*(log H)^k) ≤
      136*C*W := by
    unfold W
    linarith only [show 0 ≤ C*(H:ℝ)^2*log y*(log H)^k by positivity]
  have hleft : A*U + 7*B*V + 136*C*W ≤ (A+7*B+136*C)*(U+V+W) := by
    rw [mul_add,mul_add]
    gcongr <;> linarith
  have hdiag : |oneOffset (Ioc 0 H) (signedAnchor y)| ≤ A*U := h₁ y H hy
  have h31' : |twoOffsets (Ioc 0 H) (fun x t ↦ signedAnchor y x x x t)| ≤ B*V := h31
  have h22' : |twoOffsets (Ioc 0 H) (fun x t ↦ signedAnchor y x x t t)| ≤ B*V := h22
  exact le_trans (by linarith only [h1111,h211,h31',h22',hdiag,hw']) hleft

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.anchorMomentLaw_proof
