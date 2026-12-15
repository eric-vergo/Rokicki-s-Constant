/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordExtremalTargets

/-! # Two adjacent copies of a block with a prescribed continuation -/

open Finset
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops.Extremal

abbrev Stream := ℕ → Fin 2

def prepend (p : ℕ) (f g : Stream) : Stream :=
  fun i ↦ if i < p then f i else g (i-p)

def twice (p : ℕ) (f g : Stream) := prepend p f (prepend p f g)

def score (f : Stream) (n : ℕ) := ∑ i ∈ range n, weight f i

variable {f g : Stream} {p k : ℕ}

lemma prepend_head {i : ℕ} (h : i < p) : prepend p f g i = f i := if_pos h

lemma prepend_tail (i : ℕ) : prepend p f g (p+i) = g i := by
  simp [prepend]

lemma score_congr {n : ℕ} (h : ∀ i < n, f i = g i) : score f n = score g n := by
  apply sum_congr rfl
  intro i hi
  simp only [weight,valDigit,h i (mem_range.mp hi)]
  rfl

lemma score_cut (f g : Stream) (p n : ℕ) :
    score (prepend p f g) (p+n) = score f p + score g n := by
  unfold score
  rw [sum_range_add]
  congr 1
  · exact score_congr fun _ hi ↦ prepend_head hi
  · apply sum_congr rfl
    intro i _
    simp only [weight,valDigit,prepend_tail]
    rfl

lemma twice_end (f g : Stream) (p i : ℕ) : twice p f g (2*p+i) = g i := by
  rw [twice,two_mul,add_assoc,prepend_tail,prepend_tail]

/-- The two copies induce the same k-words, including those crossing a seam.
Only the first k−1 letters of the continuation are needed. -/
lemma duplicate (hk : k-1 ≤ p) (h : ∀ i < k-1, g i = f i) (i : ℕ) (hi : i < p) :
    word (twice p f g) k (p+i) = word (twice p f g) k i := by
  funext j
  have hj := j.isLt
  simp only [word,twice,add_assoc,prepend_tail]
  by_cases hx : i+j.val < p
  · rw [prepend_head hx,prepend_head hx]
  · rw [show i+j.val = p+(i+j.val-p) by omega,prepend_tail,prepend_tail,
      prepend_head (by omega),h _ (by omega)]

/-- For a periodic first block the common-prefix requirement does not depend
on the length of the block, even if it is shorter than k−1. -/
lemma periodic_head (hf : Function.Periodic f p) (h : ∀ i < k-1, g i = f i)
    (i : ℕ) (hi : i < p+k-1) : prepend p f g i = f i := by
  by_cases hx : i < p
  · exact prepend_head hx
  rw [show i = p+(i-p) by omega,prepend_tail,h _ (by omega),Nat.add_comm p, hf]

lemma periodic_pair (hf : Function.Periodic f p) (h : ∀ i < k-1, g i = f i)
    (i : ℕ) (hi : i < p) :
    word (twice p f g) k (p+i) = word f k i ∧ word (twice p f g) k i = word f k i := by
  have hg : ∀ j < k-1, prepend p f g j = f j :=
    fun j hj ↦ periodic_head (k := k) hf h j (by omega)
  constructor
  · funext j
    simp only [word,twice,add_assoc,prepend_tail]
    exact periodic_head (k := k) hf h _ (by omega)
  · funext j
    exact periodic_head (k := k) hf hg _ (by omega)

end RokickiConstant.MarkedMoments.Lag.Words.Loops.Extremal
