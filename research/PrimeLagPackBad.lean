/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagPackBadTargets

/-! # The common divisor of all exceptionally sparse lags in one dyadic interval -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Packing

theorem badCore_of_core (h : coreLaw) : badCoreLaw := by
  intro ε he
  obtain ⟨c,hc,h⟩ := h ε he
  refine ⟨2/c,by positivity,fun A ha ↦ ?_⟩
  filter_upwards [h A ha,eventually_gt_atTop 0] with n hn hp D hd hD K hk S hs hu hS
  have hU : S ⊆ Icc 1 (2*D) := fun j hj ↦
    mem_Icc.mpr ⟨hd.trans (mem_Icc.mp (hu hj)).1,(mem_Icc.mp (hu hj)).2⟩
  obtain ⟨g,hg,hg',d,h₁,h₂⟩ := hn _ hD S hs hU
  obtain ⟨a,ha,h₃⟩ := hS d h₁
  refine ⟨g,hg,hg',?_⟩
  have h₄ := h₂ a ha
  rw [Nat.cast_mul,Nat.cast_ofNat] at h₄
  have h₅ : (D:ℝ)*lagCount n d a ≤ K*n :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Icc.mp (hu h₁)).1)
      (Nat.cast_nonneg _)).trans h₃
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hc]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ))
  linarith only [h₄,mul_le_mul_of_nonneg_left h₅
    (by positivity : 0 ≤ ((max 1 g:ℕ):ℝ)^ε)]

theorem fewBad_of_badCore (h : badCoreLaw) : fewBadLaw := by
  intro ε he
  obtain ⟨C,hC,h⟩ := h ε he
  refine ⟨C*2^ε,by positivity,fun A ha ↦ ?_⟩
  filter_upwards [h A ha] with n hn D hD K hk
  let S := (Icc D (2*D)).filter fun d : ℕ ↦ 0 < d ∧
    ∃ a : ℕ, a ≤ 1 ∧ (d:ℝ) * lagCount n d a ≤ K*n
  change (S.card:ℝ) ≤ C*2^ε*K*(D:ℝ)^ε
  rcases S.eq_empty_or_nonempty with hs|hs
  · rw [hs,card_empty,Nat.cast_zero]
    positivity
  have hd : 1 ≤ D := by
    obtain ⟨d,hd⟩ := hs
    obtain ⟨hh,h₀,_⟩ := mem_filter.mp hd
    have := mem_Icc.mp hh
    omega
  obtain ⟨g,_,h₁,h₂⟩ := hn D hd hD K hk S hs (filter_subset ..)
    (fun d hd ↦ (mem_filter.mp hd).2.2)
  have h₃ := Real.rpow_le_rpow (Nat.cast_nonneg (max 1 g))
    (Nat.cast_le.mpr (show max 1 g ≤ 2*D by omega)) he.le
  push_cast at h₃
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h₃
  refine h₂.trans ?_
  push_cast
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ C*K)).trans_eq (by ring)

theorem common_of_badCore (h : badCoreLaw) : commonLaw := by
  obtain ⟨C,hC,h⟩ := h 1 zero_lt_one
  let K := 1/(2*C)
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K,hk,fun A ha ↦ ?_⟩
  filter_upwards [h A ha] with n hn D hd hD
  let S := (Icc D (2*D)).filter (badAt n K)
  rcases S.eq_empty_or_nonempty with hs|hs
  · exact ⟨1,by decide,fun d hu hbad ↦
      (notMem_empty d (hs ▸ (show d ∈ S from mem_filter.mpr ⟨hu,hbad⟩))).elim⟩
  obtain ⟨g,hg,_,h₂⟩ := hn D hd hD K hk.le S hs (filter_subset ..)
    (fun d hd ↦ (mem_filter.mp hd).2)
  have hp : 0 < g := by
    by_contra! ht
    rw [show g = 0 by omega,max_eq_left (by decide : 0 ≤ (1:ℕ)),Nat.cast_one,
      Real.rpow_one,mul_one,show C*K = 1/2 by unfold K; field_simp] at h₂
    linarith only [h₂,show 1 ≤ (S.card:ℝ) by exact_mod_cast hs.card_pos]
  exact ⟨g,hp,fun d hu hbad ↦ hg.2.1 hp d (mem_filter.mpr ⟨hu,hbad⟩)⟩

end RokickiConstant.MarkedMoments.Lag.Packing
#print axioms RokickiConstant.MarkedMoments.Lag.Packing.badCore_of_core
#print axioms RokickiConstant.MarkedMoments.Lag.Packing.fewBad_of_badCore
#print axioms RokickiConstant.MarkedMoments.Lag.Packing.common_of_badCore
