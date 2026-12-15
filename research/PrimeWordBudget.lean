/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordBalance
import research.PrimeWordMark

/-! # A shell discrepancy budget for words outside an arbitrary list -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

noncomputable def bad (n k : ℕ) (S : Finset (Fin k → Fin 2)) :=
  insert (2*n+1-k) ((starts n k).filter fun i ↦ primeBlock k i ∉ S)

private theorem charge {a b L i : ℕ} {B : Finset ℕ}
    (hi : i ∈ Ico a b) (hx : i ∈ B) :
    min (b-a) L ≤ #{j ∈ Ico a b | j ∈ marked B L} := by
  let s := max a (i+1-L)
  let t := min (b-a) L
  rw [mem_Ico] at hi
  have h : Ico s (s+t) ⊆ (Ico a b).filter (· ∈ marked B L) := by
    intro j hj
    rw [mem_Ico] at hj
    unfold s t at hj
    exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),mark hx (by omega) (by omega)⟩
  simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using card_le_card h

private theorem unmarked {n k a b L : ℕ} {S : Finset (Fin k → Fin 2)}
    (ha : n ≤ a) (hb : b ≤ 2*n) (hk : 0 < k) (hL : k ≤ L)
    (h : ∀ i ∈ Ico a b, i ∉ bad n k S)
    (j : ℕ) (hj : j ∈ Ico a b) (hu : j ∉ marked (bad n k S) L) :
    ∃ t, a+L ≤ t ∧ b ≤ t ∧ t ≤ 2*n ∧ ((Ico a t).image (primeBlock k)).card ≤ S.card := by
  let r := 2*n+1-k
  have hr : r ∈ bad n k S := mem_insert_self _ _
  rw [mem_Ico] at hj
  have hj' : j+L < r := by
    by_contra! hle
    exact hu (mark hr hle (by unfold r; omega))
  have hb' : b ≤ r := by
    by_contra! hlt
    exact h _ (mem_Ico.mpr (by omega)) hr
  refine ⟨max b (j+L),by omega,by omega,by unfold r at *; omega,card_le_card ?_⟩
  intro w hw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  rw [mem_Ico] at hi
  by_contra hn
  have hx : i ∈ bad n k S :=
    mem_insert_of_mem (mem_filter.mpr ⟨mem_Ico.mpr (by unfold r at *; omega),hn⟩)
  by_cases hi' : i < b
  · exact h i (mem_Ico.mpr (by omega)) hx
  · exact hu (mark hx (by omega) (by omega))

theorem word_budget {n k q : ℕ} {S : Finset (Fin k → Fin 2)} {E : ℝ}
    (hk : 0 < k) (hs : S.card ≤ k) (hq : 2*E < q)
    (he : ∀ i ≤ 3*n, |Switch.lead i| ≤ E) :
    ∃ f, budget n k 0 f ∧
      ∑ i ∈ Ico n (2*n), f i ≤ ((marked (bad n k S) ((q+1)*k)).card:ℝ) := by
  let L := (q+1)*k
  let B := bad n k S
  let f (i : ℕ) : ℝ := if i ∈ marked B L then 1 else 0
  have hf (a b : ℕ) : ∑ i ∈ Ico a b, f i = (#{i ∈ Ico a b | i ∈ marked B L}:ℝ) := by
    simp only [f,sum_boole]
  refine ⟨f,⟨by simp,fun i ↦ by unfold f; split <;> norm_num,?_⟩,?_⟩
  · intro a b ha hab hb
    simp only [sub_zero,hf,sum_Ico_eq_sub _ hab]
    change |Switch.lead b - Switch.lead a| ≤ _
    have hL : k ≤ L := by unfold L; rw [Nat.succ_mul]; omega
    by_cases h : ∀ i ∈ Ico a b, i ∉ B
    · by_cases hu : ∀ i ∈ Ico a b, i ∈ marked B L
      · rw [filter_true_of_mem hu,Nat.card_Ico]
        exact (short_span hab).trans (le_add_of_nonneg_left (by positivity))
      push Not at hu
      obtain ⟨j,hj,hu⟩ := hu
      obtain ⟨t,ht,hbt,ht',hc⟩ := unmarked ha hb hk hL h j hj hu
      have hh := balanced hk hq ht (fun i hi ↦ he i (by omega)) (hc.trans hs) b hab hbt
      exact hh.trans (le_add_of_le_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (Nat.cast_nonneg _))
    · push Not at h
      obtain ⟨i,hi,hx⟩ := h
      apply le_add_of_nonneg_of_le (by positivity)
      refine le_trans ?_ (Nat.cast_le (α := ℝ) |>.mpr (charge (L := L) hi hx))
      rw [Nat.cast_min]
      refine le_min (short_span hab) ?_
      have hq' : q ≤ L := (Nat.le_succ q).trans (Nat.le_mul_of_pos_right _ hk)
      have hqL : (q:ℝ) ≤ L := by exact_mod_cast hq'
      exact (abs_sub _ _).trans (by linarith [he a (by omega),he b (by omega)])
  · rw [hf]
    exact Nat.cast_le.mpr (card_le_card (fun i hi ↦ (mem_filter.mp hi).2))

end RokickiConstant.MarkedMoments.Lag.Words
