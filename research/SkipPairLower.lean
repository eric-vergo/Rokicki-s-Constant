/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.OrderedPairCounting

/-! # Forced collisions after deleting one symbol per triple -/

open Finset List

namespace RokickiConstant.GapWords

private theorem majority_pair (a b c : Bit) :
    ∃ e : Bit, [e,e] <+ [a,b,c] := by
  have h : ∀ x y z : Bit, x = y ∨ x = z ∨ y = z := by decide
  rcases h a b c with rfl | rfl | rfl
  · exact ⟨a, (Sublist.cons c (Sublist.refl [])).cons_cons a |>.cons_cons a⟩
  · exact ⟨a, (Sublist.cons b (Sublist.refl [a])).cons_cons a⟩
  · exact ⟨b, Sublist.cons a (Sublist.refl [b,b])⟩

private theorem compressed_lists (t r s : ℕ) (ht : 2 * t ≤ r) (hs : t ≤ s) :
    ∃ C : Finset (List Bit), C.card ≤ 2 ^ (r - t) ∧ (∀ w ∈ C, w.length = r) ∧
      ∀ l : List Bit, l.length = r + s → ∃ w ∈ C, w <+ l := by
  induction t generalizing r s with
  | zero =>
    refine ⟨Finset.univ.image (List.ofFn (α := Bit) (n := r)), ?_, ?_, ?_⟩
    · exact card_image_le.trans (by simp [ZMod.card])
    · intro w hw
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hw
      simp
    · intro l hl
      have hlen : (l.take r).length = r := by simp [hl]
      refine ⟨l.take r, ?_, take_sublist _ _⟩
      refine Finset.mem_image.mpr ⟨fun i ↦ l.get ⟨i.val, by omega⟩, mem_univ _, ?_⟩
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi hi'
        simp
  | succ t ih =>
    obtain ⟨C, hc, hw, hf⟩ := ih (r - 2) (s - 1) (by omega) (by omega)
    let F (p : Bit × List Bit) := p.1 :: p.1 :: p.2
    refine ⟨(Finset.univ ×ˢ C).image F, card_image_le.trans ?_, ?_, ?_⟩
    · rw [card_product, card_univ, ZMod.card,
        show r - (t + 1) = r - 2 - t + 1 by omega, pow_succ']
      exact Nat.mul_le_mul_left _ hc
    · intro w h
      obtain ⟨⟨b, v⟩, hp, rfl⟩ := Finset.mem_image.mp h
      have := hw v (Finset.mem_product.mp hp).2
      simp [F, this]; omega
    · intro l hl
      match l with
      | [] | [_] | [_,_] => simp at hl; omega
      | a :: b :: c :: l =>
        obtain ⟨e, he⟩ := majority_pair a b c
        obtain ⟨w, hm, hsub⟩ := hf l (by simp at hl; omega)
        exact ⟨_, Finset.mem_image.mpr ⟨(e,w), Finset.mem_product.mpr
          ⟨mem_univ _, hm⟩, rfl⟩, he.append hsub⟩

private theorem sublist_embedding {r s : ℕ} {w : List Bit} (hw : w.length = r)
    {f : Word s} (h : w <+ List.ofFn f) :
    ∃ g : Fin r ↪o Fin s, ∀ i, w.get (Fin.cast hw.symm i) = f (g i) := by
  obtain ⟨g, hg⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp h
  refine ⟨((Fin.castOrderIso hw.symm).toOrderEmbedding.trans g).trans
    (Fin.castOrderIso (List.length_ofFn (f := f))).toOrderEmbedding, fun i ↦ ?_⟩
  simpa [Fin.cast] using hg (Fin.cast hw.symm i)

/-- One deletion in each of t triples after the initial bit forces a
collision lower bound with an exponential gain of 2^t. -/
theorem card_sq_le_skipPairs (d : ℕ → Bit) (S : Finset ℕ) (j s t : ℕ)
    (ht : t ≤ s) (hj : 2 * t + 1 ≤ j) :
    (S.card : ℝ) ^ 2 ≤ 2 ^ (j - t) * pairCount S (skipMatch d j s) := by
  obtain ⟨C, hc, hw, hf⟩ := compressed_lists t (j - 1) s (by omega) ht
  have he (m : ℕ) : ∃ w : C, w.val <+ List.ofFn (block d (j - 1 + s) (m + 1)) := by
    obtain ⟨w, h, hs⟩ := hf (List.ofFn (block d (j - 1 + s) (m + 1))) (by simp)
    exact ⟨⟨w, h⟩, hs⟩
  choose w h using he
  let f (m : ℕ) : Bit × C := (d m, w m)
  have hcard : Fintype.card (Bit × C) ≤ 2 ^ (j - t) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_coe,
      show j - t = j - 1 - t + 1 by omega, pow_succ']
    exact Nat.mul_le_mul_left _ hc
  have hp : 0 ≤ pairCount S (skipMatch d j s) := by unfold pairCount; positivity
  refine (card_sq_le_pairCount f S _ ?_).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hp)
  intro m _ n _ heq
  obtain ⟨hm, hn⟩ := Prod.mk.inj heq
  have h' := h n
  rw [← hn] at h'
  obtain ⟨u, hu⟩ := sublist_embedding (hw _ (w m).property) (h m)
  obtain ⟨v, hv⟩ := sublist_embedding (hw _ (w m).property) h'
  exact ⟨hm, u, v, fun i ↦ (hu i).symm.trans (hv i)⟩

end RokickiConstant.GapWords

#print axioms RokickiConstant.GapWords.card_sq_le_skipPairs
