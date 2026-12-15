/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeBinaryWordTargets
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Mark only exits from the allowed dictionary -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Binary
open Words.Loops

variable (z : ℕ → Fin 2) (n k : ℕ) (S : Finset (Block k))

noncomputable def good := (starts n k).filter fun i ↦ word z k i ∈ S

noncomputable def exits := (omitted z n k S).filter fun i ↦ word z k (i-1) ∈ S

noncomputable def run (i : ℕ) := #{x ∈ exits z n k S | x ≤ i}

variable {z n k S}

theorem run_mono : Monotone (run z n k S) := by
  intro i j hij
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans hij⟩

theorem same_run {i j : ℕ} (hi : i ∈ good z n k S) (hj : j ∈ good z n k S)
    (h : run z n k S i = run z n k S j) :
    ∀ x ∈ Icc i j, word z k x ∈ S := by
  obtain ⟨hi,hw⟩ := mem_filter.mp hi
  have hj' := (mem_filter.mp hj).1
  rw [starts,mem_Ico] at hi hj'
  intro x hx
  rcases mem_Icc.mp hx with ⟨hix,hxj⟩
  clear hx
  induction x, hix using Nat.le_induction with
  | base => exact hw
  | succ x hix ih =>
    by_contra hn
    have he : x+1 ∈ exits z n k S := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_Ico.mpr (by omega),hn⟩, by simpa using ih (by omega)⟩
    apply h.not_lt
    refine card_lt_card ⟨?_,?_⟩
    · intro r hr
      exact mem_filter.mpr ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2.trans (by omega)⟩
    intro h
    have := (mem_filter.mp (h (mem_filter.mpr ⟨he,hxj⟩))).2
    omega

theorem missing : (Ico n (2*n) \ good z n k S).card ≤ (omitted z n k S).card + k := by
  let r := 2*n+1-k
  have hsub : Ico n (2*n) \ good z n k S ⊆ omitted z n k S ∪ Ico r (2*n) := by
    intro i hi
    obtain ⟨hi,hg⟩ := mem_sdiff.mp hi
    rw [mem_Ico] at hi
    by_cases hu : r ≤ i
    · exact mem_union_right _ (mem_Ico.mpr ⟨hu,hi.2⟩)
    have hs : i ∈ starts n k := mem_Ico.mpr ⟨hi.1,lt_of_not_ge hu⟩
    exact mem_union_left _ (mem_filter.mpr ⟨hs,fun h ↦ hg (mem_filter.mpr ⟨hs,h⟩)⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl ?_))
  rw [Nat.card_Ico]
  unfold r
  omega

private theorem rare {T : ℝ} (hT : 0 ≤ T) (D : Finset (Block k))
    {J : Finset ℕ} (hJ : J ⊆ omitted z n k (frequent z n k T))
    (hw : ∀ i ∈ J, word z k i ∈ D) : (J.card:ℝ) ≤ D.card*T := by
  let F (w : Block k) := (starts n k).filter fun i ↦ word z k i = w
  have hi : J ⊆ (D \ frequent z n k T).biUnion F := by
    intro i h
    obtain ⟨hu,hn⟩ := mem_filter.mp (hJ h)
    exact mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨hw i h,hn⟩,mem_filter.mpr ⟨hu,rfl⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hi).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ T ?_).trans ?_
  · intro w hw
    exact le_of_not_ge fun h ↦ (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) hT

theorem rare_bounds {T : ℝ} (hk : 0 < k) (hT : 0 ≤ T)
    (hs : (frequent z n k T).card ≤ 2*k) :
    ((omitted z n k (frequent z n k T)).card:ℝ) ≤ 2^k*T ∧
    ((exits z n k (frequent z n k T)).card:ℝ) ≤ 4*k*T := by
  constructor
  · simpa only [card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using
      rare (z := z) (n := n) (k := k) hT univ (Subset.refl _) (fun _ _ ↦ mem_univ _)
  cases k with
  | zero => omega
  | succ m =>
    let D := frequent z n (m+1) T
    let P := D ×ˢ (univ : Finset (Fin 2))
    let R := P.image (fun x ↦ Fin.snoc (Fin.tail x.1) x.2 : _ → Block (m+1))
    have hc : R.card ≤ 4*(m+1) := by
      refine card_image_le.trans ?_
      simp only [P,card_product,card_univ,Fintype.card_fin,D]
      omega
    refine (rare (z := z) (n := n) hT R (filter_subset _ _) ?_).trans ?_
    swap
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hT
    intro i hi
    obtain ⟨hx,hw⟩ := mem_filter.mp hi
    have hp : 0 < i := by
      by_contra! h
      exact (mem_filter.mp hx).2 (by simpa [show i=0 by omega] using hw)
    refine mem_image.mpr ⟨(word z (m+1) (i-1), word z (m+1) i (Fin.last m)),
      mem_product.mpr ⟨hw,mem_univ _⟩,?_⟩
    have he : Fin.tail (word z (m+1) (i-1)) = Fin.init (word z (m+1) i) := by
      funext t
      simp only [Fin.tail,Fin.init,word,Fin.val_succ,Fin.val_castSucc]
      congr 1
      omega
    dsimp only
    rw [he,Fin.snoc_init_self]

end RokickiConstant.MarkedMoments.Lag.Binary
