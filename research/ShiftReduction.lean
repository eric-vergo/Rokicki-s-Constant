/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.ShiftConvergent
import research.WeightedResidual

/-! # Passing from arbitrary presentations to unbounded reduced heights -/

open Real Filter Finset
namespace RokickiConstant.MixedPower

private theorem residual_pos {D : ℕ} (hd : 0 < D) (a : ℕ) :
    0 < weightedResidual rokickiConstant D a := by
  have hn : (D : ℝ) * rokickiConstant - (↑a : ℤ) ≠ 0 := by
    intro he
    apply irrational_rokickiConstant'
    refine ⟨(a:ℚ) / D, ?_⟩
    push_cast at he ⊢
    exact (div_eq_iff (by positivity : (D:ℝ) ≠ 0)).mpr
      ((sub_eq_zero.mp he).symm.trans (mul_comm _ _))
  have hp := Nat.ordCompl_pos 2 hd.ne'
  unfold weightedResidual
  exact div_pos (mul_pos (abs_pos.mpr hn) (by exact_mod_cast hp)) (by positivity)

private theorem residual_reduction {D a : ℕ} (ha : 0 < a) (hu : a ≤ D) :
    ∃ d b : ℕ, 0 < b ∧ b ≤ d ∧ d ≤ D ∧ d.Coprime b ∧
      weightedResidual rokickiConstant d b ≤ weightedResidual rokickiConstant D a := by
  obtain ⟨g,d,b,hg,hc,rfl,rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right D ha)
  have hb : 0 < b := Nat.pos_of_ne_zero fun he ↦ by simp [he] at ha
  have hbd := Nat.le_of_mul_le_mul_right hu hg
  refine ⟨d,b,hb,hbd,Nat.le_mul_of_pos_right _ hg,hc,?_⟩
  rw [mul_comm d g,mul_comm b g,Nat.cast_mul,
    weightedScaleLaw_proof _ _ _ _ hg (by positivity)]
  apply le_mul_of_one_le_left
  · exact (residual_pos (hb.trans_le hbd) _).le
  · exact one_le_pow₀ (by exact_mod_cast Nat.ordCompl_pos 2 hg.ne')

/-- Small residuals in arbitrary presentations cannot come from a bounded
set of reduced heights, since every residual there is strictly positive. -/
theorem shiftReductionLaw_proof : shiftReductionLaw := by
  intro η hη
  constructor
  · intro hf
    have ht := (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hz : Tendsto (fun D : ℕ ↦ 1/(D:ℝ)^η) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ht
    refine frequently_atTop.mpr fun N ↦ ?_
    have hfinite : ∀ᶠ D : ℕ in atTop, ∀ d ∈ Icc 1 N, ∀ b ∈ Icc 1 d,
        1/(D:ℝ)^η < weightedResidual rokickiConstant d b := by
      exact (Finset.eventually_all _).mpr fun d hd ↦
        (Finset.eventually_all _).mpr fun b _ ↦
          hz.eventually_lt_const (residual_pos (mem_Icc.mp hd).1 b)
    obtain ⟨D,⟨a,ha,hu,he⟩,hs,hsmall⟩ :=
      (hf.and_eventually (hfinite.and (hz.eventually_lt_const (by norm_num : (0:ℝ)<1/2)))).exists
    obtain ⟨d,b,hb,hbd,hd,hc,hr⟩ := residual_reduction ha hu
    have hdn : N < d := by
      by_contra! h
      exact (hs d (mem_Icc.mpr ⟨hb.trans_le hbd,h⟩) b
        (mem_Icc.mpr ⟨hb,hbd⟩)).not_ge (hr.trans he)
    obtain ⟨n,k,u,q,i,hn,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,hi,hh⟩ :=
      (shiftCertificateLaw_proof _ _ _ _ hsmall).mp ⟨hb,hbd,hc,hr.trans he⟩
    have hd₀ := hb.trans_le hbd
    exact ⟨d,hdn.le,b,n,k,u,q,i,hn,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,hi,
      hh.trans (one_div_le_one_div_of_le (by positivity)
        (rpow_le_rpow (by positivity) (by exact_mod_cast hd) hη.le))⟩
  · intro hf
    refine hf.mono ?_
    rintro D ⟨a,ha⟩
    obtain ⟨hp,hu,_,he⟩ := shiftCertificate_sound ha
    exact ⟨a,hp,hu,he⟩

theorem shiftTest_of_lower (h : weightedLowerLaw) : shiftTestLaw := by
  intro η hη hf halg
  obtain ⟨D,⟨a,ha⟩,hh⟩ := (hf.and_eventually
    (h _ irrational_rokickiConstant' halg η hη)).exists
  obtain ⟨hp,hu,_,he⟩ := shiftCertificate_sound ha
  exact (hh a (by omega) (by omega)).not_ge he

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.shiftReductionLaw_proof
#print axioms RokickiConstant.MixedPower.shiftTest_of_lower
