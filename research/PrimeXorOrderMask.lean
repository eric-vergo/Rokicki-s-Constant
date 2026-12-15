/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorOrderBridgeTargets

/-! # Cost of selecting sign products by their exact support size -/

open Finset Filter Topology
open scoped symmDiff
namespace RokickiConstant.PrimeXor
open GapWords DampedRace

private theorem meet_bound (I : Finset ℕ) (i L : ℕ) :
    ((range L).filter (fun j ↦ ¬ Disjoint (shift I i) (shift I j))).card ≤ I.card^2 := by
  let T := (I ×ˢ I).image (fun z ↦ i + z.1 - z.2)
  have hu : (range L).filter (fun j ↦ ¬ Disjoint (shift I i) (shift I j)) ⊆ T := by
    intro j hj
    obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp (mem_filter.mp hj).2
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,he⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,by dsimp; omega⟩
  exact (card_le_card hu).trans (card_image_le.trans (by rw [card_product,sq]))

open scoped Classical in
private theorem full_eq (S : Set ℕ) (x : ℕ → Bit) (L m : ℕ) (I : Finset ℕ) :
    whole S x L m I = (∑ i ∈ range L, ∑ j ∈ range L,
      if 2*I.card ∈ S then character x I (m+i) * character x I (m+j) else 0) / (L:ℝ)^2 := by
  classical
  by_cases h : 2*I.card ∈ S
  · simp only [whole,h,ite_true,div_pow,sq (∑ _ ∈ range _, _),sum_mul,mul_sum]
    rw [sum_comm]
  · simp [whole,h]

theorem maskLossLaw_proof : maskLossLaw := by
  classical
  intro S x L m I hl
  let a i j := character x I (m+i) * character x I (m+j)
  let e i j := (if (shift I i ∆ shift I j).card ∈ S then a i j else 0) -
    (if 2*I.card ∈ S then a i j else 0)
  have h (i j) : |e i j| ≤ if ¬ Disjoint (shift I i) (shift I j) then (1:ℝ) else 0 := by
    by_cases hd : Disjoint (shift I i) (shift I j)
    · have hs (k) : (shift I k).card = I.card :=
        card_image_of_injective _ (add_right_injective _)
      simp [e,hd,symmDiff_eq_union hd,card_union_of_disjoint hd,hs,two_mul]
    · rw [ite_eq_left hd]
      have ha : |a i j| = 1 := by simp [a,abs_mul,abs_character]
      unfold e
      split_ifs <;> simp [ha]
  have hrow (i : ℕ) : |∑ j ∈ range L, e i j| ≤ (I.card:ℝ)^2 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ ↦ h i j).trans ?_)
    rw [sum_boole]
    exact_mod_cast meet_bound I i L
  rw [selected,full_eq,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (L:ℝ)^2)]
  simp only [← sum_sub_distrib]
  refine (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ ↦ hrow i)) (by positivity)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  field_simp

end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.maskLossLaw_proof
