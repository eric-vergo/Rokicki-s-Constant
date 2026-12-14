/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.WordEditTargets

/-! # Anchored mismatches, edit alignments and insertions -/

open List Finset

namespace RokickiConstant.GapWords

private theorem aligned_tail {u v : List Bit} (h : u.length = v.length) :
    Alignment u v u.length := by
  induction u generalizing v with
  | nil =>
    have : v = [] := by simpa using h.symm
    subst v
    exact .nil
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v => exact .replace a b (ih (by simpa using h))

private theorem copy_prefix (p : List Bit) {u v : List Bit} {k : ℕ} (h : Alignment u v k) :
    Alignment (p ++ u) (p ++ v) k := by
  induction p with
  | nil => exact h
  | cons a p ih => exact .copy a ih

private theorem common_of_alignment {u v : List Bit} {k : ℕ} (h : Alignment u v k) :
    ∃ w, w <+ u ∧ w <+ v ∧ u.length ≤ w.length + k := by
  induction h with
  | nil => exact ⟨[], .refl _, .refl _, by simp⟩
  | copy b _ ih =>
    obtain ⟨w, ha, hb, hc⟩ := ih
    exact ⟨b :: w, ha.cons_cons _, hb.cons_cons _, by simp; omega⟩
  | replace a b _ ih =>
    obtain ⟨w, ha, hb, hc⟩ := ih
    exact ⟨w, ha.cons _, hb.cons _, by simp; omega⟩
  | dropLeft a _ ih =>
    obtain ⟨w, ha, hb, hc⟩ := ih
    exact ⟨w, ha.cons _, hb, by simp; omega⟩
  | dropRight b _ ih =>
    obtain ⟨w, ha, hb, hc⟩ := ih
    exact ⟨w, ha, hb.cons _, by omega⟩

private theorem common_of_insertions {u v z : List Bit} (hu : u <+ z) (hv : v <+ z) :
    ∃ w, w <+ u ∧ w <+ v ∧ u.length + v.length ≤ z.length + w.length := by
  induction hu generalizing v with
  | slnil =>
    cases hv
    exact ⟨[], .refl _, .refl _, by simp⟩
  | cons a _ ih =>
    cases hv with
    | cons _ hv =>
      obtain ⟨w, ha, hb, hc⟩ := ih hv
      exact ⟨w, ha, hb, by simp; omega⟩
    | cons_cons _ hv =>
      obtain ⟨w, ha, hb, hc⟩ := ih hv
      exact ⟨w, ha, hb.cons _, by simp; omega⟩
  | cons_cons a _ ih =>
    cases hv with
    | cons _ hv =>
      obtain ⟨w, ha, hb, hc⟩ := ih hv
      exact ⟨w, ha.cons _, hb, by simp; omega⟩
    | cons_cons _ hv =>
      obtain ⟨w, ha, hb, hc⟩ := ih hv
      exact ⟨a :: w, ha.cons_cons _, hb.cons_cons _, by simp; omega⟩

private theorem common_embedding {r s : ℕ} {w : List Bit} (hw : w.length = r)
    {f : Word s} (h : w <+ List.ofFn f) :
    ∃ g : Fin r ↪o Fin s, ∀ i, w.get (Fin.cast hw.symm i) = f (g i) := by
  obtain ⟨g, hg⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp h
  refine ⟨((Fin.castOrderIso hw.symm).toOrderEmbedding.trans g).trans
    (Fin.castOrderIso (List.length_ofFn (f := f))).toOrderEmbedding, fun i ↦ ?_⟩
  simpa [Fin.cast] using hg (Fin.cast hw.symm i)

private theorem common_of_list {d : ℕ → Bit} {j t m n : ℕ} (ht : t < j)
    (he : d m = d n) {w : List Bit} (hm : w <+ suffixBits d j m) (hn : w <+ suffixBits d j n)
    (hw : j - t - 1 ≤ w.length) : commonSubword d j t m n := by
  let r := j - t - 1
  have hl : (w.take r).length = r := by rw [length_take, min_eq_left hw]
  unfold suffixBits at hm hn
  rw [show j - 1 = r + t by unfold r; omega] at hm hn
  obtain ⟨f, hf⟩ := common_embedding hl ((take_sublist _ _).trans hm)
  obtain ⟨g, hg⟩ := common_embedding hl ((take_sublist _ _).trans hn)
  exact ⟨he, f, g, fun i ↦ (hf i).symm.trans (hg i)⟩

private theorem prefix_eq {d : ℕ → Bit} {j t m n : ℕ} (ht : t < j)
    (h : block d (j - t) m = block d (j - t) n) :
    d m = d n ∧ (suffixBits d j m).take (j - t - 1) = (suffixBits d j n).take (j - t - 1) := by
  refine ⟨by simpa [block] using congrFun h ⟨0, by omega⟩, ?_⟩
  apply List.ext_getElem
  · simp [suffixBits]
  intro i hi hi'
  simp [suffixBits] at hi
  have he := congrFun h ⟨1 + i, by omega⟩
  simpa [suffixBits, block, Nat.add_assoc] using he

private theorem hammingComparison (d : ℕ → Bit) (t : ℕ → ℕ) (ht : ∀ j, 0 < j → t j < j) :
    editComparison d t (hammingMatch d t) := by
  intro j hj
  have h := ht j hj
  refine ⟨h, fun m n ↦ ?_⟩
  constructor
  · intro he
    refine ⟨(prefix_eq h he).1, ?_⟩
    unfold hammingDist
    have hc : (Finset.Ico (j - t j - 1) (j - 1)).card = t j := by rw [Nat.card_Ico]; omega
    rw [← hc]
    apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
    intro i hi
    have hne := (Finset.mem_filter.mp hi).2
    refine Finset.mem_Ico.mpr ⟨?_, i.isLt⟩
    by_contra! hh
    apply hne
    simpa [block, Nat.add_assoc] using congrFun he ⟨1 + i.val, by omega⟩
  rintro ⟨h0, he⟩
  let r := j - t j - 1
  unfold hammingDist at he
  rw [show j - 1 = r + t j by unfold r; omega] at he
  let A := Finset.univ.filter fun i : Fin (r + t j) ↦
    block d (r + t j) (m + 1) i ≠ block d (r + t j) (n + 1) i
  have hc : r ≤ Aᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    change A.card ≤ t j at he
    omega
  obtain ⟨B, hb, hcard⟩ := exists_subset_card_eq hc
  let f := B.orderEmbOfFin hcard
  refine ⟨h0, f, f, fun i ↦ ?_⟩
  by_contra hn
  exact Finset.mem_compl.mp (hb (orderEmbOfFin_mem B hcard i))
    (Finset.mem_filter.mpr ⟨mem_univ _, hn⟩)

private theorem alignmentComparison (d : ℕ → Bit) (t : ℕ → ℕ) (ht : ∀ j, 0 < j → t j < j) :
    editComparison d t (alignmentMatch d t) := by
  intro j hj
  have h := ht j hj
  refine ⟨h, fun m n ↦ ?_⟩
  constructor
  · intro he
    obtain ⟨h0, hp⟩ := prefix_eq h he
    let r := j - t j - 1
    let u := suffixBits d j m
    let v := suffixBits d j n
    have hl : (u.drop r).length = (v.drop r).length := by simp [u,v,suffixBits]
    refine ⟨h0, (u.drop r).length, by simp [u,r,suffixBits]; omega, ?_⟩
    have ha := copy_prefix (u.take r) (aligned_tail hl)
    change u.take r = v.take r at hp
    rwa [take_append_drop, hp, take_append_drop] at ha
  rintro ⟨h0, k, hk, he⟩
  obtain ⟨w, ha, hb, hc⟩ := common_of_alignment he
  refine common_of_list h h0 ha hb ?_
  simp [suffixBits] at hc
  omega

private theorem insertionComparison (d : ℕ → Bit) (t : ℕ → ℕ) (ht : ∀ j, 0 < j → t j < j) :
    editComparison d t (insertionMatch d t) := by
  intro j hj
  have h := ht j hj
  refine ⟨h, fun m n ↦ ?_⟩
  constructor
  · intro he
    obtain ⟨h0, hp⟩ := prefix_eq h he
    let r := j - t j - 1
    let u := suffixBits d j m
    let v := suffixBits d j n
    refine ⟨h0, u ++ v.drop r, by simp [u,v,r,suffixBits]; omega, sublist_append_left _ _, ?_⟩
    have hv := (List.take_sublist r u).append (Sublist.refl (v.drop r))
    change u.take r = v.take r at hp
    rwa [hp, take_append_drop] at hv
  rintro ⟨h0, z, hz, ha, hb⟩
  obtain ⟨w, hu, hv, hc⟩ := common_of_insertions ha hb
  refine common_of_list h h0 hu hv ?_
  simp [suffixBits] at hc
  omega

theorem wordEditLaw_proof : wordEditLaw :=
  fun d t ht ↦ ⟨hammingComparison d t ht, alignmentComparison d t ht, insertionComparison d t ht⟩

end RokickiConstant.GapWords

#print axioms RokickiConstant.GapWords.wordEditLaw_proof
