/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordExtremalBlocks
import research.PrimeWordSlopePeakTargets

/-! # Splicing two periodic streams at a long common prefix -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops.Slope
open Extremal

/-- Two positive blocks, then n negative blocks, then the positive stream. -/
def splice (p q n : ℕ) (f g : Stream) : Stream := twice q g (prepend (n*p) f g)

def total (a m : ℕ) (f : Stream) (l : ℕ) := ∑ i ∈ range l, slopeWeight a m f i

variable {f g : Stream} {a m p q n k : ℕ}

lemma total_eq {l : ℕ} (h : ∀ i < l, f i = g i) : total a m f l = total a m g l := by
  apply sum_congr rfl
  intro i hi
  simp only [slopeWeight,h i (mem_range.mp hi)]

lemma total_prepend (a m : ℕ) (f g : Stream) (p q : ℕ) :
    total a m (prepend p f g) (p+q) = total a m f p + total a m g q := by
  unfold total
  rw [sum_range_add]
  congr 1
  · exact total_eq fun _ hi ↦ prepend_head hi
  · apply sum_congr rfl
    intro i _
    simp only [slopeWeight,prepend_tail]

lemma many (hf : Function.Periodic f p) (n i : ℕ) : f (n*p+i) = f i := by
  rw [Nat.add_comm]
  simpa using hf.nat_mul n i

lemma manyTotal (hf : Function.Periodic f p) (h : total a m f p = -1) (n : ℕ) :
    total a m f (n*p) = -(n:ℤ) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have he : (∑ i ∈ range p, slopeWeight a m f (n*p+i)) = total a m f p := by
      apply sum_congr rfl
      intro i _
      simp only [slopeWeight,many hf]
    unfold total at ih ⊢
    rw [Nat.succ_mul,sum_range_add,ih,he,h]
    omega

lemma splice_totals (hf : Function.Periodic f p)
    (hs : total a m f p = -1) (ht : total a m g q = 1) (n : ℕ) :
    total a m (splice p q n f g) q = 1 ∧
    (∑ i ∈ range (2*q+n*p-q), slopeWeight a m (splice p q n f g) (q+i)) = 1-(n:ℤ) := by
  refine ⟨(total_eq fun _ hi ↦ prepend_head hi).trans ht,?_⟩
  rw [show 2*q+n*p-q = q+n*p by omega]
  have he : total a m (prepend (n*p) f g) (n*p) = -(n:ℤ) :=
    (total_eq fun _ hi ↦ prepend_head hi).trans (manyTotal hf hs n)
  have h : total a m (prepend q g (prepend (n*p) f g)) (q+n*p) = 1-(n:ℤ) := by
    rw [total_prepend,ht,he,sub_eq_add_neg]
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro i _
  simp only [slopeWeight,splice,twice,prepend_tail]

/-- All starts have representatives in two complete periods. This holds
even if the common prefix extends beyond the end of either period. -/
lemma splice_words (hp : 0 < p) (hq : 0 < q) (hf : Function.Periodic f p)
    (hg : Function.Periodic g q) (he : ∀ i < k-1, f i = g i) (n : ℕ) :
    let z := splice p q n f g
    word z k 0 = word z k q ∧ word z k q = word z k (2*q+n*p) ∧
      visits z k 0 q q (2*q+n*p) ≤ p+q := by
  intro z
  let h := prepend (n*p) f g
  have hper : Function.Periodic f (n*p) := by simpa using hf.nat_mul n
  have head (i : ℕ) (hi : i < n*p+k-1) : h i = f i :=
    periodic_head (k := k) hper (fun j hj ↦ (he j hj).symm) _ hi
  have hprefix (i : ℕ) (hi : i < k-1) : h i = g i := (head _ (by omega)).trans (he i hi)
  have ha (i : ℕ) (hi : i < q) : word z k (q+i) = word g k i ∧ word z k i = word g k i :=
    periodic_pair hg hprefix i hi
  have hq₀ : word z k q = word g k 0 := by simpa using (ha 0 hq).1
  have endword : word z k (2*q+n*p) = word g k 0 := by
    funext j
    simp only [word,z,splice,add_assoc,twice_end,prepend_tail,zero_add]
  refine ⟨(ha 0 hq).2.trans hq₀.symm,hq₀.trans endword.symm,?_⟩
  let A := (range p).image (word f k)
  let B := (range q).image (word g k)
  have hs : (Icc 0 q ∪ Icc q (2*q+n*p)).image (word z k) ⊆ A ∪ B := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    simp only [mem_union,mem_Icc] at hi
    rw [mem_union]
    rcases lt_or_ge i q with h₁|h₁
    · exact Or.inr (mem_image.mpr ⟨i,mem_range.mpr h₁,(ha i h₁).2.symm⟩)
    rcases lt_or_ge i (2*q) with h₂|h₂
    · exact Or.inr (mem_image.mpr ⟨i-q,mem_range.mpr (by omega),
        by simpa only [Nat.add_sub_of_le h₁] using (ha (i-q) (by omega)).1.symm⟩)
    rcases lt_or_eq_of_le (show i ≤ 2*q+n*p by omega) with h₃|rfl
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h₂
      left
      refine mem_image.mpr ⟨l%p,mem_range.mpr (Nat.mod_lt _ hp),?_⟩
      funext j
      simp only [word,z,splice,add_assoc,twice_end]
      rw [show prepend (n*p) f g (l+j) = f (l+j) from head _ (by omega)]
      have hdiv : l / p * p + (l%p+j) = l+j := by
        rw [← add_assoc,mul_comm,add_comm (p * _),Nat.mod_add_div]
      exact (many hf (l/p) (l%p+j)).symm.trans (congrArg f hdiv)
    · exact Or.inr (mem_image.mpr ⟨0,mem_range.mpr hq,endword.symm⟩)
  refine (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add ?_ ?_))
  · exact card_image_le.trans_eq (card_range p)
  · exact card_image_le.trans_eq (card_range q)

end RokickiConstant.MarkedMoments.Lag.Words.Loops.Slope
