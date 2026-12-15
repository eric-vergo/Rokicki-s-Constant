/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordBudget

/-! # Only four neighbors per frequent binary word can meet a rare run -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

private def neighbors {m : ℕ} (S : Finset (Fin (m+1) → Fin 2)) :=
  let P := S ×ˢ (univ : Finset (Fin 2))
  P.image (fun x ↦ Fin.snoc (Fin.tail x.1) x.2 : _ → Fin (m+1) → Fin 2) ∪
    P.image (fun x ↦ Fin.cons x.2 (Fin.init x.1) : _ → Fin (m+1) → Fin 2)

private theorem card_neighbors {m : ℕ} (S : Finset (Fin (m+1) → Fin 2)) :
    (neighbors S).card ≤ 4*S.card := by
  unfold neighbors
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  simp only [card_product,card_univ,Fintype.card_fin]
  omega

private theorem overlap (m i : ℕ) :
    Fin.tail (primeBlock (m+1) i) = Fin.init (primeBlock (m+1) (i+1)) := by
  funext t
  apply Fin.ext
  simp [Fin.tail,Fin.init,primeBlock,Nat.add_assoc,Nat.add_comm 1]

private theorem near_boundary {n m i : ℕ} {S : Finset (Fin (m+1) → Fin 2)}
    (hi : i ∈ starts n (m+1)) (hn : i ≠ n)
    (hedge : i-1 ∉ bad n (m+1) S ∨ i+1 ∉ bad n (m+1) S) :
    primeBlock (m+1) i ∈ neighbors S := by
  rw [starts,mem_Ico] at hi
  have hg (j : ℕ) (hj : n ≤ j) (hj' : j ≤ 2*n+1-(m+1)) (hb : j ∉ bad n (m+1) S) :
      primeBlock (m+1) j ∈ S := by
    by_contra h
    exact hb (mem_insert.mpr (or_iff_not_imp_left.mpr fun hne ↦
      mem_filter.mpr ⟨mem_Ico.mpr (by omega),h⟩))
  rcases hedge with h|h
  · refine mem_union_left _ (mem_image.mpr
      ⟨(primeBlock (m+1) (i-1), primeBlock (m+1) i (Fin.last m)),
        mem_product.mpr ⟨hg _ (by omega) (by omega) h,mem_univ _⟩,?_⟩)
    dsimp only
    rw [overlap,Nat.sub_add_cancel (by omega),Fin.snoc_init_self]
  · refine mem_union_right _ (mem_image.mpr
      ⟨(primeBlock (m+1) (i+1), primeBlock (m+1) i 0),
        mem_product.mpr ⟨hg _ (by omega) (by omega) h,mem_univ _⟩,?_⟩)
    dsimp only
    rw [← overlap,Fin.cons_self_tail]

noncomputable def frequent (n k : ℕ) (T : ℝ) :=
  univ.filter fun w : Fin k → Fin 2 ↦ T ≤ (copies n k w : ℝ)

private theorem rare_count (n k : ℕ) (T : ℝ) (hT : 0 ≤ T) (S : Finset (Fin k → Fin 2)) :
    (#{i ∈ starts n k | primeBlock k i ∉ frequent n k T ∧ primeBlock k i ∈ S} : ℝ) ≤
      S.card*T := by
  let F (w : Fin k → Fin 2) := (starts n k).filter fun i ↦ primeBlock k i = w
  have hi : (starts n k).filter (fun i ↦ primeBlock k i ∉ frequent n k T ∧ primeBlock k i ∈ S)
      ⊆ (S \ frequent n k T).biUnion F := by
    intro i h
    obtain ⟨hi,hn,hs⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨hs,hn⟩,mem_filter.mpr ⟨hi,rfl⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hi).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ T ?_).trans ?_
  · intro w hw
    exact le_of_not_ge fun h ↦ (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) hT

theorem rare_bounds_of_card (n k : ℕ) (hk : 0 < k) (T : ℝ) (hT : 0 ≤ T)
    {p : ℕ} (hs : (frequent n k T).card ≤ p) :
    ((bad n k (frequent n k T)).card : ℝ) ≤ 2^k*T+1 ∧
    ((boundary (bad n k (frequent n k T))).card : ℝ) ≤ 4*p*T+2 := by
  constructor
  · have h := rare_count n k T hT univ
    simp only [mem_univ,and_true,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
      Nat.cast_ofNat] at h
    exact (Nat.cast_le.mpr (card_insert_le _ _)).trans (by push_cast; linarith)
  cases k with
  | zero => omega
  | succ m =>
    let S := frequent n (m+1) T
    let R := neighbors S
    let J := (starts n (m+1)).filter
      fun i ↦ primeBlock (m+1) i ∉ S ∧ primeBlock (m+1) i ∈ R
    have hsub : boundary (bad n (m+1) S) ⊆ insert n (insert (2*n+1-(m+1)) J) := by
      intro i hi
      obtain ⟨hb,he⟩ := mem_filter.mp hi
      refine mem_insert.mpr (or_iff_not_imp_left.mpr fun hn ↦ ?_)
      rcases mem_insert.mp hb with rfl | hr
      · exact mem_insert_self _ _
      obtain ⟨hu,hw⟩ := mem_filter.mp hr
      exact mem_insert_of_mem (mem_filter.mpr ⟨hu,hw,near_boundary hu hn he⟩)
    have h₀ : (boundary (bad n (m+1) S)).card ≤ J.card + 2 :=
      (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _)))
    have h₁ : (J.card:ℝ) ≤ R.card*T := rare_count _ _ _ hT R
    have h₂ : (R.card:ℝ) ≤ 4*(p:ℝ) := by
      exact_mod_cast (card_neighbors S).trans (Nat.mul_le_mul_left 4 hs)
    refine (Nat.cast_le.mpr h₀).trans ?_
    rw [Nat.cast_add,Nat.cast_ofNat]
    exact add_le_add_left (h₁.trans (mul_le_mul_of_nonneg_right h₂ hT)) _

theorem rare_bounds (n k : ℕ) (hk : 0 < k) (T : ℝ) (hT : 0 ≤ T)
    (hs : (frequent n k T).card ≤ k) :
    ((bad n k (frequent n k T)).card : ℝ) ≤ 2^k*T+1 ∧
    ((boundary (bad n k (frequent n k T))).card : ℝ) ≤ 4*k*T+2 := by
  exact rare_bounds_of_card n k hk T hT hs

end RokickiConstant.MarkedMoments.Lag.Words
