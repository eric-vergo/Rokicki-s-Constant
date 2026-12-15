/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeTemplateMatch
import research.PrimeTemplateTail

/-! # Only nearby signed powers can change protected rational bits -/

open Finset Real Filter
namespace RokickiConstant.MarkedMoments.Lag.Template
open Stammer

theorem finiteSignedLaw_proof : finiteSignedLaw := by
  intro n P t q u hp ht hq hm hu s σ hσ he
  let r := s ∩ Ioc n (2*n+P+1)
  let W := fun v ↦ Ico (v-(P+2)) v
  have hs : {i ∈ Ico n (2*n) | rokickiDigit i ≠ rootGridDigit u (2^t*q) i} ⊆
      r.biUnion W := by
    intro i hi
    obtain ⟨h,he'⟩ := mem_filter.mp hi
    rw [mem_Ico] at h
    by_contra hx
    have hg : ∀ v ∈ s, i < v → i+P+2 < v := by
      intro v hv hv'
      by_contra! hh
      exact hx (mem_biUnion.mpr ⟨v,mem_inter.mpr ⟨hv,mem_Ioc.mpr (by omega)⟩,
        mem_Ico.mpr (by omega)⟩)
    obtain ⟨C,hC⟩ := sparse_integer hσ i P hg
    exact he' (protected_bit hp (ht.trans h.1) h.2 hq hm hu hC he)
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  rw [mul_comm (P+2)]
  refine (sum_le_card_nsmul _ _ (P+2) (fun v _ ↦ ?_)).trans_eq (smul_eq_mul ..)
  simp only [W,Nat.card_Ico]
  omega

theorem signedLaw_of_grid (h : gridLaw) : signedLaw := by
  intro ε hε
  obtain ⟨c,hc,hs⟩ := h ε hε
  refine ⟨c/3,by positivity,fun A hA ↦ ?_⟩
  filter_upwards [hs A hA] with n hn P hp hP u t q ht hq hm hu s σ hσ he
  have hh := finiteSignedLaw_proof n P t q u hp ht hq hm hu s σ hσ he
  have ht' := (hn P hp hP u t q ht hq hm).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by positivity))
  have hb : (P:ℝ) + 2 ≤ 3*P := by exact_mod_cast (show P+2 ≤ 3*P by omega)
  push_cast at ht'
  rw [show (2:ℝ)+ε=1+ε+1 by ring,Real.rpow_add_one (by positivity : (P:ℝ) ≠ 0)]
  linarith only [ht',mul_le_mul_of_nonneg_right hb
    (by positivity : 0 ≤ (P:ℝ)^(1+ε) * (s ∩ Ioc n (2*n+P+1)).card)]

end RokickiConstant.MarkedMoments.Lag.Template

#print axioms RokickiConstant.MarkedMoments.Lag.Template.finiteSignedLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Template.signedLaw_of_grid
