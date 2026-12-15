/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLiftInterval

/-! # Full endpoints are separated and retries inject into short gaps -/

open Filter Finset
namespace RokickiConstant.GapModel.LiftPlan

variable {M N : ℕ} (P : LiftPlan M N)

private def full (i : ℕ) : Prop :=
  ∃ j, P.endpoint j = i ∧ P.endpoint j = P.aim (P.edge j)

private theorem spacing {n i k : ℕ} (hi : n ≤ i) (hik : i < k) (hf : P.full i)
    (hg : P.full k) : i + P.L n ≤ k := by
  obtain ⟨j,rfl,_⟩ := hf
  obtain ⟨r,rfl,hr⟩ := hg
  have h := P.rising.monotone (show j+1 ≤ r from P.endpoint_strict.lt_iff_lt.mp hik)
  rw [P.ends] at h
  have := P.mono (show n ≤ P.edge r by omega)
  have := P.width (P.edge r)
  unfold aim at hr
  omega

private theorem count_full (n : ℕ) (S : Finset ℕ) (hs : S ⊆ Ico n (2*n))
    (hf : ∀ i ∈ S, P.full i) : S.card * P.L n ≤ n + P.L n := by
  have h : (S ×ˢ range (P.L n)).card ≤ (Ico n (2*n+P.L n)).card := by
    apply card_le_card_of_injOn (fun z ↦ z.1 + z.2)
    · rintro ⟨i,j⟩ h
      obtain ⟨hi,hj⟩ := mem_product.mp h
      have := mem_Ico.mp (hs hi)
      have := mem_range.mp hj
      exact mem_Ico.mpr (by dsimp; omega)
    · rintro ⟨i,j⟩ h ⟨k,l⟩ h' he
      obtain ⟨hi,hj⟩ := mem_product.mp h
      obtain ⟨hk,hl⟩ := mem_product.mp h'
      have := mem_range.mp hj
      have := mem_range.mp hl
      dsimp at he
      rcases lt_trichotomy i k with hik|hik|hik
      · have := P.spacing (mem_Ico.mp (hs hi)).1 hik (hf _ hi) (hf _ hk)
        omega
      · exact Prod.ext hik (show j = l by omega)
      · have := P.spacing (mem_Ico.mp (hs hk)).1 hik (hf _ hk) (hf _ hi)
        omega
  rw [card_product,card_range,Nat.card_Ico] at h
  omega

theorem edit_count (d : ℕ → ℕ) {n : ℕ} (hn : 0 < n) (hl : P.L (2*n) ≤ n) :
    edits (P.output d) primes n * P.L n ≤
      n + P.L n + 2 * shortCount (P.cap (2*n)) (3*n) * P.L n := by
  classical
  let I := Ico n (2*n)
  let E := I.filter fun i ↦ P.z i ≠ primes i
  let F := I.filter P.full
  let U := I.filter fun i ↦ P.extra d i ≠ 0 ∧ ¬P.full i
  have hb : E.card ≤ shortCount (P.cap (2*n)) (3*n) := by
    refine card_le_card_of_injOn (fun i ↦ i-1) ?_ ?_
    · intro i hi
      obtain ⟨hh,he⟩ := mem_filter.mp hi
      have := mem_Ico.mp hh
      have h := P.sparse (i-1) (by rwa [Nat.sub_add_cancel (by omega)])
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),h.trans (Nat.le_add_right ..)⟩
    · intro i hi k hk he
      have := mem_Ico.mp (mem_filter.mp hi).1
      have := mem_Ico.mp (mem_filter.mp hk).1
      dsimp at he; omega
  have hu : U.card ≤ shortCount (P.cap (2*n)) (3*n) := by
    refine card_le_card_of_injOn P.aim ?_ (Set.injOn_of_injective P.aim_strict.injective)
    intro i hi
    obtain ⟨hh,he,hf⟩ := mem_filter.mp hi
    obtain ⟨j,rfl⟩ := P.extra_nonzero he
    have h : step primes (P.aim (P.edge j)) ≤ P.cap (P.edge j) := by
      by_contra! h
      exact hf ⟨j,rfl,ite_eq_left h⟩
    have ht : P.endpoint j = P.edge j := ite_eq_right (not_lt.mpr h)
    rw [ht] at hh ⊢
    have hi := (mem_Ico.mp hh).2.le
    have := P.mono hi
    exact mem_filter.mpr ⟨mem_range.mpr (by unfold aim; omega),h.trans (P.cap_mono hi)⟩
  have hf := P.count_full n F (filter_subset ..) (fun _ h ↦ (mem_filter.mp h).2)
  have he : edits (P.output d) primes n ≤ (F ∪ (E ∪ U)).card := by
    refine card_le_card fun i hi ↦ ?_
    obtain ⟨hh,hx⟩ := mem_filter.mp hi
    by_cases h : P.full i
    · exact mem_union_left _ (mem_filter.mpr ⟨hh,h⟩)
    by_cases h' : P.z i = primes i
    · have hv : P.extra d i ≠ 0 := fun ht ↦ hx (by rw [output,ht,add_zero,h'])
      exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hh,hv,h⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hh,h'⟩))
  have := card_union_le F (E ∪ U)
  have := card_union_le E U
  have hx := Nat.mul_le_mul_right (P.L n) (show edits (P.output d) primes n ≤
      F.card + 2*shortCount (P.cap (2*n)) (3*n) by omega)
  rw [Nat.add_mul] at hx
  omega

end RokickiConstant.GapModel.LiftPlan
