/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapWeightFiber
import research.GapFoldResidue
import research.GapWordGrid

/-! # From empirical two-gap costs to one-step word collisions -/

open Finset
namespace RokickiConstant.GapCarry

noncomputable def prefixMass (I : Finset ℕ) (L j i : ℕ) : ℝ :=
  (I.filter fun u ↦ prefixAt L j u = prefixAt L j i).card

private theorem prefix_cut {L j i v : ℕ} (he : prefixAt L (j+1) i = prefixAt L (j+1) v) :
    prefixAt L j i = prefixAt L j v ∧ pastLabel L (i+2*j) = pastLabel L (v+2*j) :=
  ⟨funext fun k ↦ congrFun he k.castSucc, congrFun he (Fin.last j)⟩

private theorem packet_congr {L j i v : ℕ} (hi : L+2 ≤ i) (hv : L+2 ≤ v)
    (he : pastLabel L (i+2*j) = pastLabel L (v+2*j))
    (ha : pastLabel L (i+2*j-2) = pastLabel L (v+2*j-2)) :
    innovation j i ≡ innovation j v [MOD 2^L] := by
  have h₁ := pastLabel_add (show L ≤ i+2*j-2 by omega) 2
  have h₂ := pastLabel_add (show L ≤ v+2*j-2 by omega) 2
  rw [Nat.sub_add_cancel (by omega),he,ha] at h₁
  rw [Nat.sub_add_cancel (by omega)] at h₂
  exact Nat.ModEq.add_left_cancel' _ (h₁.symm.trans h₂)

private theorem ratio_pos {L j : ℕ} {I : Finset ℕ} {i : ℕ} {x : ℝ}
    (hi : i ∈ I) (hq : 0 < geometricPair x (innovation j i)) : 0 < pairRatio I L j x i := by
  have hp : i ∈ predecessors I L j i := mem_filter.mpr ⟨hi,rfl,rfl⟩
  have hv : 0 < (predecessors I L j i).card := card_pos.mpr ⟨i,hp⟩
  exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨hp,rfl⟩⟩))
    (mul_pos (Nat.cast_pos.mpr hv) hq)

private theorem extended_fiber {L j : ℕ} {I : Finset ℕ} {x : ℝ}
    (hx : 200 ≤ x) (hL : 2 ≤ L) (ha : (1-2/x)^(2^(L-2):ℕ) ≤ 1/16)
    (hi : ∀ i ∈ I, L+2 ≤ i) (hq : ∀ i ∈ I, 0 < geometricPair x (innovation j i))
    (v : ℕ) :
    let F := I.filter fun i ↦ prefixAt L (j+1) i = prefixAt L (j+1) v
    ∑ i ∈ F, prefixMass I L (j+1) i ≤ (29/50)/x *
      ∑ i ∈ F, prefixMass I L j i * pairRatio I L j x i := by
  intro F
  let J := I.filter fun i ↦ prefixAt L j i = prefixAt L j v
  let A i := pastLabel L (i+2*j-2)
  let ratio := pairRatio I L j x
  have hf (i) (h : i ∈ F) : i ∈ I := (mem_filter.mp h).1
  have he (i) (h : i ∈ F) := (mem_filter.mp h).2
  have hfj : F ⊆ J := fun _ h ↦ mem_filter.mpr ⟨hf _ h,(prefix_cut (he _ h)).1⟩
  have hp : ∀ i ∈ F, 0 < ratio i := fun i h ↦ ratio_pos (hf i h) (hq _ (hf i h))
  have hn : ∑ i ∈ F, (ratio i)⁻¹ ≤ J.card * ((29/50)/x) := by
    refine conditional_inverse (innovation j) A hfj (fun _ h ↦ hq _ (hf _ h)) ?_ ?_
    · intro i h
      have hG : predecessors I L j i = J.filter fun u ↦ A u = A i := by
        unfold predecessors J A
        rw [(prefix_cut (he i h)).1,filter_filter]
      unfold ratio pairRatio
      rw [hG]
    · intro a
      refine geometric_fold hx hL ha _ ?_ ?_
      · intro n h
        obtain ⟨i,hu,rfl⟩ := mem_image.mp h
        exact hq _ (hf i (mem_filter.mp hu).1)
      intro n h m g
      obtain ⟨i,hu,rfl⟩ := mem_image.mp h
      obtain ⟨k,hw,rfl⟩ := mem_image.mp g
      obtain ⟨hu',hu''⟩ := mem_filter.mp hu
      obtain ⟨hw',hw''⟩ := mem_filter.mp hw
      exact packet_congr (hi i (hf _ hu')) (hi k (hf _ hw'))
        (prefix_cut ((he i hu').trans (he k hw').symm)).2 (hu''.trans hw''.symm)
  have h₁ (i) (h : i ∈ F) : prefixMass I L (j+1) i = F.card := by
    unfold prefixMass F
    rw [he i h]
  have h₂ (i) (h : i ∈ F) :
      prefixMass I L j i * pairRatio I L j x i = J.card * ratio i := by
    unfold prefixMass J
    rw [(prefix_cut (he i h)).1]
  rw [sum_congr rfl h₁,sum_const,nsmul_eq_mul,← sq,sum_congr rfl h₂,← mul_sum]
  refine (reciprocal_cauchy hp).trans ((mul_le_mul_of_nonneg_right hn
    (sum_nonneg fun i h ↦ (hp i h).le)).trans_eq ?_)
  ring

theorem innovation_step {L j h : ℕ} {I : Finset ℕ} {x : ℝ}
    (hx : 200 ≤ x) (hL : 2 ≤ L) (ha : (1-2/x)^(2^(L-2):ℕ) ≤ 1/16)
    (hi : ∀ i ∈ I, L+2 ≤ i) (hb : innovationBudget I L h x) (hj : j ≤ h) :
    ∑ i ∈ I, prefixMass I L (j+1) i ≤ (29/40)/x * ∑ i ∈ I, prefixMass I L j i := by
  obtain ⟨hq,hratio⟩ := hb j hj
  have hx' : 0 < x := by linarith
  have hm : ∀ i ∈ I, prefixAt L (j+1) i ∈ I.image (prefixAt L (j+1)) :=
    fun _ hi ↦ mem_image_of_mem _ hi
  refine le_trans (b := (29/50)/x *
    ∑ i ∈ I, prefixMass I L j i * pairRatio I L j x i) ?_ ?_
  · rw [← sum_fiberwise_of_maps_to hm,← sum_fiberwise_of_maps_to hm
      (fun i ↦ prefixMass I L j i * pairRatio I L j x i),mul_sum]
    refine sum_le_sum fun _ h ↦ ?_
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact extended_fiber hx hL ha hi hq v
  · refine (mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ (29/50)/x)).trans_eq ?_
    rw [← mul_assoc,show (29/50)/x*(5/4)=(29/40)/x by ring]
    rfl

end RokickiConstant.GapCarry
