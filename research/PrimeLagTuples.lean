/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagLoss
import research.PrimeDifferenceCutoff
import Mathlib.Data.Nat.Choose.Bounds

/-! # Averaging the moving-tuple bound over sets of positive offsets -/

open Finset Real Filter
namespace RokickiConstant.PrimeTupleSelberg

/-- Delete the larger endpoint of a marked difference. The smaller endpoint,
possibly zero, determines which offset to restore. -/
private theorem multiplicity (k H d : ℕ) :
    #{S ∈ (Icc 1 H).powersetCard (k+1) | d ∈ differences (insert 0 S)} ≤
      H^k * (k+1) := by
  let B (T : Finset ℕ) := (insert 0 T).image fun i ↦ insert (i+d) T
  have hb (T) (ht : T ∈ (Icc 1 H).powersetCard k) : (B T).card ≤ k+1 := by
    have := (mem_powersetCard.mp ht).2
    exact card_image_le.trans ((card_insert_le ..).trans (by omega))
  refine (card_le_card (t := ((Icc 1 H).powersetCard k).biUnion B) ?_).trans
    ((card_biUnion_le ..).trans ((sum_le_sum hb).trans ?_))
  · intro S hs
    obtain ⟨hs,hd⟩ := mem_filter.mp hs
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hs
    have hpos := difference_pos hd
    obtain ⟨⟨j,i⟩,hij,he⟩ := mem_image.mp (mem_erase.mp hd).2
    change j-i=d at he
    obtain ⟨hj,hi⟩ := mem_product.mp hij
    have hj' : j ∈ S := (mem_insert.mp hj).resolve_left (by omega)
    have hi' : i ∈ insert 0 (S.erase j) := by
      rcases mem_insert.mp hi with rfl|hi
      · exact mem_insert_self ..
      exact mem_insert_of_mem (mem_erase.mpr ⟨by omega,hi⟩)
    refine mem_biUnion.mpr ⟨S.erase j,mem_powersetCard.mpr ⟨(erase_subset ..).trans hsub,?_⟩,
      mem_image.mpr ⟨i,hi',?_⟩⟩
    · rw [card_erase_of_mem hj',hc,Nat.add_sub_cancel]
    · rw [show i+d=j by omega, insert_erase hj']
  · rw [sum_const,smul_eq_mul,card_powersetCard,Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.mul_le_mul_right _ (Nat.choose_le_pow H k)

private theorem dominate {k H : ℕ} {S : Finset ℕ} (hs : S ∈ (Icc 1 H).powersetCard (k+1)) :
    ∏ d ∈ differences (insert 0 S), tripleLoss d ≤
      ∑ d ∈ Ioc 0 H, if d ∈ differences (insert 0 S) then tripleLoss d ^ ((k+2)^2) else 0 := by
  obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hs
  let T := insert 0 S
  have ht : T.card ≤ k+2 := (card_insert_le ..).trans (by omega)
  have hd : (differences T).card ≤ (k+2)^2 := by
    refine (card_le_card (erase_subset ..)).trans (card_image_le.trans ?_)
    rw [card_product,sq]
    exact Nat.mul_le_mul ht ht
  have hne : (differences T).Nonempty := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨i-0,difference_mem (mem_insert_of_mem hi) (mem_insert_self ..) (mem_Icc.mp (hsub hi)).1⟩
  obtain ⟨m,hm,hmax⟩ := exists_max_image _ tripleLoss hne
  have hm' : m ∈ Ioc 0 H := by
    refine mem_Ioc.mpr ⟨difference_pos hm,?_⟩
    obtain ⟨⟨i,j⟩,hij,he⟩ := mem_image.mp (mem_erase.mp hm).2
    change i-j=m at he
    have hi : i ≤ H := by
      rcases mem_insert.mp (mem_product.mp hij).1 with rfl|hi
      · exact Nat.zero_le _
      exact (mem_Icc.mp (hsub hi)).2
    omega
  have hu : ∏ d ∈ differences T, tripleLoss d ≤ tripleLoss m ^ ((k+2)^2) := by
    refine le_trans ?_ (pow_le_pow_right₀ (one_le_tripleLoss (difference_pos hm)) hd)
    rw [← prod_const]
    exact Finset.prod_le_prod (fun d _ ↦ loss_nonneg d) hmax
  rw [← sum_filter]
  exact hu.trans (single_le_sum (fun d _ ↦ pow_nonneg (loss_nonneg d) _)
    (mem_filter.mpr ⟨hm',hm⟩))

theorem tuple_mean (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ,
      ∑ S ∈ (Icc 1 H).powersetCard (k+1), ∏ d ∈ differences (insert 0 S), tripleLoss d ≤
        C * H^(k+1) := by
  obtain ⟨D,hD,hh⟩ := lossMoments_proof ((k+2)^2)
  refine ⟨(k+1:ℝ)*D,by positivity,fun H ↦ ?_⟩
  refine (sum_le_sum fun S hs ↦ dominate hs).trans ?_
  rw [sum_comm]
  let B := (H:ℝ)^k * (k+1:ℝ)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hh H) (by unfold B; positivity : 0 ≤ B)).trans_eq ?_)
  · rw [mul_sum]
    refine sum_le_sum fun d _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (loss_nonneg _) _)
    unfold B
    exact_mod_cast multiplicity k H d
  · unfold B
    ring

end RokickiConstant.PrimeTupleSelberg
#print axioms RokickiConstant.PrimeTupleSelberg.tuple_mean
