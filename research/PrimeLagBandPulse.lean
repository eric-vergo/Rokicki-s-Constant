/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandClass
import research.PrimeLagBandOrient

/-! # A shared unit residue and both physical interval boundaries -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band

private theorem common_residue {B : Finset ℕ} (hb : ∀ p ∈ B, Nat.Prime p)
    {k Y Z : ℕ} (a d : Fin k → ℕ) (hd : commonModulus d ∣ period B)
    (hl : commonModulus d < Y) {E : ℝ} (hE : 0 ≤ E)
    (hv : primeDiscrepancy Y Z (commonModulus d) E) (right : Bool) :
    |(#{p ∈ intervalPrimes Y Z | solves a d (orient (commonModulus d) right p)} : ℝ) -
      (intervalPrimes Y Z).card * pulseMean (period B) a d| ≤ E := by
  let m := commonModulus d
  have hm : 0 < m := ((period_squarefree hb).squarefree_of_dvd hd).ne_zero.bot_lt
  have hM : pulseMean (period B) a d = average true m (fun u ↦
      if solves a d u then 1 else 0) := by
    refine Eq.trans ?_ (restrictMeanLaw_proof B hb m hd (fun u ↦ if solves a d u then 1 else 0)
      (fun i j hij ↦ if_congr (same_pulse a d hij) rfl rfl))
    unfold pulseMean
    exact congrArg (average true _) (funext fun _ ↦ if_congr Iff.rfl rfl rfl)
  rw [hM]
  by_cases h : ∃ v, m.Coprime v ∧ solves a d v
  · obtain ⟨v,hc,hs⟩ := h
    have hP (p : ℕ) : solves a d (orient m right p) ↔ p ≡ orient m right v [MOD m] :=
      (pulse_class _ _ hs _).trans (orient_iff hm right p v)
    have hu : average true m (fun u ↦ if solves a d u then 1 else 0) = 1/(m.totient:ℝ) := by
      refine Eq.trans ?_ (unit_class hm hc)
      exact congrArg (average true m) (funext fun u ↦ if_congr (pulse_class _ _ hs u) rfl rfl)
    rw [hu,mul_one_div,filter_congr (fun p _ ↦ hP p)]
    exact hv _ (orient_unit hm hc right)
  have hu : average true m (fun u ↦ if solves a d u then 1 else 0) = 0 := by
    unfold average
    rw [sum_eq_zero,zero_div]
    intro u hu
    exact if_neg fun hs ↦ h ⟨u,(mem_filter.mp hu).2.symm,hs⟩
  have hz : {p ∈ intervalPrimes Y Z | solves a d (orient m right p)} = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp ↦ ?_
    obtain ⟨hp,hs⟩ := mem_filter.mp hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    have hc : m.Coprime p :=
      (hp.coprime_iff_not_dvd.mpr fun hd ↦
        (Nat.le_of_dvd hm hd).not_gt (hl.trans_le (mem_Ico.mp hi).1)).symm
    exact h ⟨_,orient_unit hm hc right,hs⟩
  change |(#{p ∈ intervalPrimes Y Z | solves a d (orient m right p)} : ℝ) - _| ≤ _
  rw [hz,hu]
  simpa using hE

theorem pulseComparison_proof : pulseComparison := by
  intro B hb k H Y Z hy a d ha hd hl E hE hv right
  let m := commonModulus d
  let S := {p ∈ intervalPrimes Y Z | solves a d (orient m right p)}
  let T := {p ∈ intervalPrimes Y Z | ∀ i, offset right p (a i) ∈ Ico Y Z ∧
    d i ∣ offset right p (a i)}
  have hm : 0 < m := ((period_squarefree hb).squarefree_of_dvd hd).ne_zero.bot_lt
  have he (p) (hp : p ∈ intervalPrimes Y Z) (i) :
      d i ∣ offset right p (a i) ↔ d i ∣ orient m right p + a i :=
    offset_iff hm (dvd_common d i) right
      ((ha i).trans (hy.trans (mem_Ico.mp (mem_filter.mp hp).1).1))
  have h₁ : T ⊆ S := by
    intro p hp
    obtain ⟨hi,hu⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hi,fun i ↦ (he p hi i).mp (hu i).2⟩
  have h₂ : S ⊆ T ∪ (Ico Y (Y+H) ∪ Ico (Z-H) Z) := by
    intro p hp
    obtain ⟨hi,hu⟩ := mem_filter.mp hp
    have h₃ := mem_Ico.mp (mem_filter.mp hi).1
    by_cases hs : p ∈ Ico Y (Y+H) ∪ Ico (Z-H) Z
    · exact mem_union_right _ hs
    simp only [mem_union,mem_Ico] at hs
    refine mem_union_left _ (mem_filter.mpr ⟨hi,fun i ↦
      ⟨mem_Ico.mpr ?_,(he p hi i).mpr (hu i)⟩⟩)
    have := ha i
    cases right <;> simp [offset] <;> omega
  have h₃ := (card_le_card h₂).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_union_le ..) _))
  rw [Nat.card_Ico,Nat.card_Ico] at h₃
  have hc : (S.card:ℝ) ≤ T.card + 2 * (H:ℝ) := by exact_mod_cast
    (show S.card ≤ T.card + 2 * H by omega)
  have ht : (T.card:ℝ) ≤ S.card := by exact_mod_cast card_le_card h₁
  have hr := abs_le.mp (common_residue hb a d hd hl hE hv right)
  change |(T.card:ℝ) - _| ≤ _
  apply abs_le.mpr
  change -E ≤ (S.card:ℝ) - _ ∧ (S.card:ℝ) - _ ≤ E at hr
  constructor <;> linarith only [hc,ht,hr.1,hr.2,Nat.cast_nonneg (α:=ℝ) H]

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.pulseComparison_proof
