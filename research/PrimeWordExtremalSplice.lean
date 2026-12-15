/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordExtremalBlocks

/-! # Splicing two signed blocks with a common prefix -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops.Extremal

def splice (p q : ℕ) (f g : Stream) := twice p f (twice q g f)

lemma splice_tail (p q : ℕ) (f g : Stream) (k i : ℕ) :
    word (splice p q f g) k (2*p+i) = word (twice q g f) k i := by
  funext j
  simp only [word,splice,add_assoc,twice_end]

lemma splice_scores {p q : ℕ} {f g : Stream} (hf : score f p = 1) (hg : score g q = -1) :
    score (splice p q f g) p = 1 ∧
    (∑ i ∈ range (2*p+2*q-p), weight (splice p q f g) (p+i)) = -1 := by
  constructor
  · exact (score_congr fun _ hi ↦ prepend_head hi).trans hf
  · rw [show 2*p+2*q-p = p+(q+q) by omega]
    have hs : score (prepend p f (twice q g f)) (p+(q+q)) = -1 := by
      rw [score_cut,twice,score_cut,hf,hg]
      have he : score (prepend q g f) q = -1 :=
        (score_congr fun _ hi ↦ prepend_head hi).trans hg
      rw [he]; norm_num
    refine Eq.trans ?_ hs
    apply sum_congr rfl
    intro i _
    simp only [splice,twice,weight,valDigit,prepend_tail]
    rfl

/-- Representatives are starts in the first copy of each block. -/
lemma splice_words {p q k : ℕ} {f g : Stream} (hp : 0 < p) (hq : k-1 ≤ q)
    (hf : Function.Periodic f p) (he : ∀ i < k-1, f i = g i) :
    word (splice p q f g) k 0 = word (splice p q f g) k p ∧
    word (splice p q f g) k p = word (splice p q f g) k (2*p+2*q) ∧
    visits (splice p q f g) k 0 p p (2*p+2*q) ≤ p+q := by
  let z := splice p q f g
  have hw : ∀ i < k-1, twice q g f i = f i := by
    intro i hi
    exact (prepend_head (by omega : i < q)).trans (he i hi).symm
  have ha (i) (hi : i < p) : word z k (p+i) = word f k i ∧ word z k i = word f k i :=
    periodic_pair hf hw i hi
  have h₀ : word z k p = word f k 0 := by simpa using (ha 0 hp).1
  have hend : word z k (2*p+2*q) = word f k 0 := by
    rw [show word z k (2*p+2*q) = _ from splice_tail p q f g k (2*q)]
    funext i
    simp only [word,twice_end,zero_add]
  refine ⟨(ha 0 hp).2.trans h₀.symm,h₀.trans hend.symm,?_⟩
  let A := (range p).image (word f k)
  let B := (range q).image (word (twice q g f) k)
  have hs : (Icc 0 p ∪ Icc p (2*p+2*q)).image (word z k) ⊆ A ∪ B := by
    intro w hw'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw'
    simp only [mem_union,mem_Icc] at hi
    rw [mem_union]
    rcases lt_or_ge i p with h|h
    · exact Or.inl (mem_image.mpr ⟨i,mem_range.mpr h,(ha i h).2.symm⟩)
    rcases lt_or_ge i (2*p) with h'|h'
    · left
      exact mem_image.mpr ⟨i-p,mem_range.mpr (by omega),
        by simpa only [Nat.add_sub_of_le h] using (ha (i-p) (by omega)).1.symm⟩
    rcases lt_or_eq_of_le (show i ≤ 2*p+2*q by omega) with h''|rfl
    · right
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h'
      rw [splice_tail]
      rcases lt_or_ge a q with hl|hl
      · exact mem_image_of_mem _ (mem_range.mpr hl)
      exact mem_image.mpr ⟨a-q,mem_range.mpr (by omega),
        by simpa only [Nat.add_sub_of_le hl] using (duplicate hq he (a-q) (by omega)).symm⟩
    · exact Or.inl (mem_image.mpr ⟨0,mem_range.mpr hp,hend.symm⟩)
  refine (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add ?_ ?_))
  · exact card_image_le.trans_eq (card_range p)
  · exact card_image_le.trans_eq (card_range q)

end RokickiConstant.MarkedMoments.Lag.Words.Loops.Extremal
