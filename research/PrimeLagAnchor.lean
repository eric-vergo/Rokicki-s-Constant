/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagAnchorTargets
import research.PrimeLagTurn
import research.external.PrimeLagCompat

/-! # A simultaneous shifted congruence at a prime, including the window boundaries -/

open Finset
namespace RokickiConstant.MarkedMoments.Lag

private def orientation (m : ℕ) (right : Bool) := if right then m-1 else 1

private theorem orient_coprime {m : ℕ} (hm : 0 < m) (right : Bool) :
    m.Coprime (orientation m right) := by
  cases right
  · exact Nat.coprime_one_right _
  change m.Coprime (m-1)
  have h : (m-1+1).Coprime (m-1) := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  rwa [Nat.sub_add_cancel hm] at h

private theorem offset_class (right : Bool) {p a d m : ℕ} (ha : a ≤ p)
    (hm : 0 < m) (hd : d ∣ m) :
    d ∣ offset right p a ↔ p ≡ a * orientation m right [MOD d] := by
  cases right
  · simpa [offset,orientation] using ((Nat.modEq_iff_dvd' ha).symm.trans
      (show a ≡ p [MOD d] ↔ p ≡ a [MOD d] from ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩))
  have hb : a * (m-1) + a ≡ 0 [MOD d] := by
    rw [Nat.modEq_zero_iff_dvd,← Nat.mul_succ,show (m-1).succ=m by omega]
    exact dvd_mul_of_dvd_right hd _
  change d ∣ p+a ↔ p ≡ a * (m-1) [MOD d]
  rw [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h ↦ Nat.ModEq.add_right_cancel' a (h.trans hb.symm),
    fun h ↦ (h.add_right a).trans hb⟩

private theorem coprime_offset {d p a c : ℕ} (hc : d.Coprime c) (hp : p ≡ a*c [MOD d]) :
    d.Coprime p ↔ d.Coprime a := by
  have he : d.Coprime p ↔ d.Coprime (a*c) := by
    rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,hp.gcd_eq,
      ← Nat.coprime_iff_gcd_eq_one,Nat.coprime_comm]
  rw [he,Nat.coprime_mul_iff_right,and_iff_left hc]

private theorem residue_estimate {Y Z a b d e c : ℕ} {E : ℝ}
    (hm₀ : 0 < d.lcm e) (hm : d.lcm e < Y) (hc : (d.lcm e).Coprime c)
    (hE : 0 ≤ E) (hv : primeDiscrepancy Y Z (d.lcm e) E) :
    |(#{p ∈ intervalPrimes Y Z | p ≡ a*c [MOD d] ∧ p ≡ b*c [MOD e]}:ℝ) -
      (intervalPrimes Y Z).card * jointDensity a b (Nat.dist a b) d e| ≤ E := by
  let P := fun p ↦ p ≡ a*c [MOD d] ∧ p ≡ b*c [MOD e]
  have hd := hc.of_dvd_left (Nat.dvd_lcm_left d e)
  have he := hc.of_dvd_left (Nat.dvd_lcm_right d e)
  unfold jointDensity
  split
  · rename_i h
    obtain ⟨ha,hb,hh⟩ := h
    obtain ⟨v,h₁,h₂⟩ := Nat.chineseRemainder' (((dist_dvd ..).mp hh).mul_right c)
    have h₃ : (d.lcm e).Coprime v :=
      (Nat.coprime_mul_iff_left.mpr ⟨(coprime_offset hd h₁).mpr ha,
        (coprime_offset he h₂).mpr hb⟩).of_dvd_left
        (Nat.lcm_dvd (dvd_mul_right d e) (dvd_mul_left e d))
    have h₄ (p) : P p ↔ p ≡ v [MOD d.lcm e] := by
      rw [← lag_lcm]
      exact ⟨fun h ↦ ⟨h.1.trans h₁.symm,h.2.trans h₂.symm⟩,
        fun h ↦ ⟨h.1.trans h₁,h.2.trans h₂⟩⟩
    change |(#{p ∈ intervalPrimes Y Z | P p}:ℝ) - _| ≤ _
    simp_rw [h₄,mul_one_div]
    exact hv v h₃
  · rename_i h
    have hs : {p ∈ intervalPrimes Y Z | P p} = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp ↦ ?_
      obtain ⟨hp,h₁,h₂⟩ := mem_filter.mp hp
      obtain ⟨hi,hp⟩ := mem_filter.mp hp
      have hl := hm.trans_le (mem_Ico.mp hi).1
      have hm' : (d.lcm e).Coprime p :=
        (hp.coprime_iff_not_dvd.mpr fun h ↦ (Nat.le_of_dvd hm₀ h).not_gt hl).symm
      have hg := hd.of_dvd_left (Nat.gcd_dvd_left d e)
      have hu := (h₁.of_dvd (Nat.gcd_dvd_left d e)).symm.trans (h₂.of_dvd (Nat.gcd_dvd_right d e))
      exact h ⟨(coprime_offset hd h₁).mp (hm'.of_dvd_left (Nat.dvd_lcm_left ..)),
        (coprime_offset he h₂).mp (hm'.of_dvd_left (Nat.dvd_lcm_right ..)),
        (dist_dvd ..).mpr (Nat.ModEq.cancel_right_of_coprime hg.gcd_eq_one hu)⟩
    change |(#{p ∈ intervalPrimes Y Z | P p}:ℝ) - _| ≤ _
    rw [hs]
    simpa using hE

theorem jointCountLaw_proof : jointCountLaw := by
  intro Y Z H a b d e E right hd he hm hy ha hb hE hv
  let m := d.lcm e
  let c := orientation m right
  let S := {p ∈ intervalPrimes Y Z | p ≡ a*c [MOD d] ∧ p ≡ b*c [MOD e]}
  let T := {p ∈ intervalPrimes Y Z | offset right p a ∈ Ico Y Z ∧
    offset right p b ∈ Ico Y Z ∧ d ∣ offset right p a ∧ e ∣ offset right p b}
  have hp : 0 < m := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd.ne' he.ne')
  have hq (p) (h : p ∈ intervalPrimes Y Z) :
      (d ∣ offset right p a ∧ e ∣ offset right p b) ↔
        (p ≡ a*c [MOD d] ∧ p ≡ b*c [MOD e]) := by
    have hu := (mem_Ico.mp (mem_filter.mp h).1).1
    exact and_congr (offset_class right (ha.trans (hy.trans hu)) hp (Nat.dvd_lcm_left ..))
      (offset_class right (hb.trans (hy.trans hu)) hp (Nat.dvd_lcm_right ..))
  have h₁ : T ⊆ S := by
    intro p h
    obtain ⟨hi,_,_,h⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hi,(hq p hi).mp h⟩
  have h₂ : S ⊆ T ∪ (Ico Y (Y+H) ∪ Ico (Z-H) Z) := by
    intro p h
    obtain ⟨hi,h⟩ := mem_filter.mp h
    have h₃ := mem_Ico.mp (mem_filter.mp hi).1
    by_cases hs : p ∈ Ico Y (Y+H) ∪ Ico (Z-H) Z
    · exact mem_union_right _ hs
    simp only [mem_union,mem_Ico] at hs
    exact mem_union_left _ (mem_filter.mpr ⟨hi,mem_Ico.mpr (by cases right <;> simp [offset] <;> omega),
      mem_Ico.mpr (by cases right <;> simp [offset] <;> omega),(hq p hi).mpr h⟩)
  have h₃ := (card_le_card h₂).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_union_le ..) _))
  rw [Nat.card_Ico,Nat.card_Ico] at h₃
  have hc : (S.card:ℝ) ≤ T.card + 2 * (H:ℝ) := by exact_mod_cast
    (show S.card ≤ T.card + 2 * H by omega)
  have hb' : (T.card:ℝ) ≤ S.card := by exact_mod_cast card_le_card h₁
  have hr := abs_le.mp (residue_estimate (a:=a) (b:=b) hp hm (orient_coprime hp right) hE hv)
  change |(T.card:ℝ) - _| ≤ _
  apply abs_le.mpr
  change -E ≤ (S.card:ℝ) - _ ∧ (S.card:ℝ) - _ ≤ E at hr
  constructor <;> linarith only [hc,hb',hr.1,hr.2,Nat.cast_nonneg (α:=ℝ) H]

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.jointCountLaw_proof
