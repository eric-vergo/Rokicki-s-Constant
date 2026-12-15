/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLatticePad

/-! # Charging both padding and retries to small gaps -/

open Finset Filter Real
namespace RokickiConstant.GapModel
namespace Box.Lattice.Schedule

variable {b c M N : ℕ} {A : Bases b c} (S : Schedule A M N) (d : S.scheme.Digits)

def short (i : ℕ) := step primes i ≤ 3*S.R.W.cap i

open Classical in
noncomputable def kept (i : ℕ) :=
  if S.short (i-1) ∨ S.short (A.target i) then primes i else S.seq d i

private lemma ordinary {i : ℕ} (hi : S.kept d i ≠ primes i)
    (he : ¬exceptional (b*c) S.R.W.cap i) :
    ∃ j, S.last j = i ∧ S.last j = A.target (S.edge j) := by
  have hz : S.R.W.base i = primes i := by
    by_contra hn
    have hp : 0 < i := by
      by_contra! h
      exact hn ((S.R.W.active i).early _ (h.trans (Nat.zero_le _)))
    have hs := (S.R.W.active i).sparse (i-1) (by rw [Nat.sub_add_cancel hp]; exact hn)
    exact he (Or.inl (hs.trans (Nat.le_add_right ..)))
  unfold kept at hi
  split at hi
  · contradiction
  rename_i hg
  have hd : S.pad i = 0 := ite_eq_right (fun h ↦ hg (Or.inl h.2))
  have hm : i ∈ Set.range S.last := by
    by_contra h
    exact hi (by rw [seq,padded,hz,hd,S.extra_zero d h,add_zero,add_zero])
  obtain ⟨j,rfl⟩ := hm
  refine ⟨j,rfl,?_⟩
  by_cases h : 3*S.R.W.cap (A.target (S.edge j)) < step primes (A.target (S.edge j))
  · exact ite_eq_left h
  have hv : S.last j = S.edge j := ite_eq_right h
  rw [hv] at hg
  exact (hg (Or.inr (not_lt.mp h))).elim

lemma spacing : spaced (b*c) S.R.W.cap (S.kept d) := by
  intro i j hi he hj he' hij
  obtain ⟨u,rfl,_⟩ := S.ordinary d hi he
  obtain ⟨v,rfl,hv⟩ := S.ordinary d hj he'
  have huv := S.rising.monotone (show u+1 ≤ v from S.last_mono.lt_iff_lt.mp hij)
  rw [S.ends] at huv
  have := (width_mono (b*c) (show S.last u ≤ S.edge v by omega)).trans (A.span_le _).1
  unfold Bases.target at hv
  omega

open Classical in
noncomputable def charges (n : ℕ) := (Ico n (2*n)).filter S.short

lemma sparse {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((S.charges n).card:ℝ) * log (log n) ≤ ε*n := by
  classical
  filter_upwards [tiny_short S.R.W.tiny_three he,loglog_grows.eventually_ge_atTop 0] with n hu hl
  obtain ⟨m,hm,hs⟩ := hu
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hl) hs
  apply card_le_card
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_Ico.mp hi; omega),h.trans (hm _ hi)⟩

lemma count {n : ℕ} (hg : A.g.factorial ≤ n) (hw : criticalWidth (2*n) ≤ n) :
    edits (S.seq d) primes n ≤ edits (S.kept d) primes n +
      1 + 2*(S.charges n).card + (S.charges (2*n)).card := by
  classical
  let I := Ico n (2*n)
  let J := I.filter fun i ↦ S.kept d i ≠ primes i
  let U := I.filter fun i ↦ S.short (i-1)
  let V := I.filter fun i ↦ S.short (A.target i)
  have hu : U.card ≤ (insert (n-1) (S.charges n)).card := by
    refine card_le_card_of_injOn (fun i ↦ i-1) ?_ ?_
    · intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      have := mem_Ico.mp hi
      by_cases h : i = n
      · exact mem_insert.mpr (.inl (by simp [h]))
      exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_Ico.mpr (by dsimp; omega),he⟩))
    intro i hi j hj he
    have := mem_Ico.mp (mem_filter.mp hi).1
    have := mem_Ico.mp (mem_filter.mp hj).1
    dsimp at he; omega
  have hv : V.card ≤ (S.charges n ∪ S.charges (2*n)).card := by
    refine card_le_card_of_injOn _ ?_ (Set.injOn_of_injective A.target_mono.injective)
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have ha := mem_Ico.mp hi
    have := (width_le A.big i).trans ((critical_mono ha.2.le).trans hw)
    have := (A.span_le i).2
    have := A.target_ge i
    rcases lt_or_ge (A.target i) (2*n) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr (by omega),he⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨h,by unfold Bases.target; omega⟩,he⟩)
  have ht : edits (S.seq d) primes n ≤ (J ∪ (U ∪ V)).card := by
    refine card_le_card fun i hi ↦ ?_
    obtain ⟨hh,hx⟩ := mem_filter.mp hi
    by_cases h : S.short (i-1) ∨ S.short (A.target i)
    · apply mem_union_right
      rcases h with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hh,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hh,h⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hh,by rw [kept,ite_eq_right h]; exact hx⟩)
  change _ ≤ J.card + _ + _ + _
  have := card_insert_le (n-1) (S.charges n)
  have := card_union_le (S.charges n) (S.charges (2*n))
  have := card_union_le J (U ∪ V)
  have := card_union_le U V
  omega

end Box.Lattice.Schedule

end RokickiConstant.GapModel
