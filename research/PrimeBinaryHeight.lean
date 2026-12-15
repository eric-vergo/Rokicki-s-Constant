/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeBinaryRuns
import research.PrimeWordLoopBinary
import Mathlib.Data.Int.Interval

/-! # Signed prefix heights of an arbitrary binary stream -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Binary
open Words.Loops

def height (z : ℕ → Fin 2) (i : ℕ) := ∑ j ∈ range i, weight z j

variable {z : ℕ → Fin 2} {k t : ℕ} {S : Finset (Block k)}

theorem height_real (i : ℕ) : (height z i : ℝ) = lead z i := by
  simp only [height, lead, Int.cast_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases h : z j = 1
  · norm_num [weight, valDigit, sign, h]
  · have h₀ : z j = 0 := by omega
    norm_num [weight, valDigit, sign, h₀]

theorem height_diff {a b : ℕ} (h : a ≤ b) :
    ∑ i ∈ range (b-a), weight z (a+i) = height z b - height z a := by
  rw [eq_sub_iff_add_eq, add_comm, height, ← sum_range_add, Nat.add_sub_of_le h, height]

theorem height_bound {i : ℕ} {E : ℝ} (h : |lead z i| ≤ E) :
    height z i ∈ Icc (-(⌊E⌋₊:ℤ)) ⌊E⌋₊ := by
  have hn : (height z i).natAbs ≤ ⌊E⌋₊ := by
    apply Nat.le_floor
    simpa [height_real] using h
  rw [mem_Icc]
  omega

private theorem crossed (h : ℕ → ℤ) (hu : ∀ i, h (i+1) ≤ h i + 1)
    {a b : ℕ} (hab : a ≤ b) :
    Ico (h a) (h b) ⊆ (Ico a b).image h := by
  intro x hx
  rw [mem_Ico] at hx
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b hb ih =>
    by_cases hlt : x < h b
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp (ih ⟨hx.1,hlt⟩)
      exact mem_image.mpr ⟨i,mem_Ico.mpr (by rw [mem_Ico] at hi; omega),rfl⟩
    · exact mem_image.mpr ⟨b,mem_Ico.mpr (by omega),by have := hu b; omega⟩

theorem height_span {a b : ℕ} (hab : a ≤ b) :
    |lead z b - lead z a| ≤ (((Ico a b).image (height z)).card:ℝ) := by
  have hs (i : ℕ) : height z i - 1 ≤ height z (i+1) ∧ height z (i+1) ≤ height z i + 1 := by
    unfold height
    rw [Finset.sum_range_succ]
    unfold weight
    split <;> omega
  rw [← height_real,← height_real,← Int.cast_sub,← Int.cast_abs]
  suffices |height z b - height z a| ≤ (((Ico a b).image (height z)).card:ℤ) by exact_mod_cast this
  have up := card_le_card (crossed (height z) (fun i ↦ (hs i).2) hab)
  have dn := card_le_card (crossed (fun i ↦ -height z i)
    (fun i ↦ by have := (hs i).1; omega) hab)
  have hm : ((Ico a b).image (fun i ↦ -height z i)).card ≤ ((Ico a b).image (height z)).card := by
    simpa only [image_image,Function.comp_def] using
      (card_image_le (s := (Ico a b).image (height z)) (f := Neg.neg))
  rw [Int.card_Ico] at up dn
  exact abs_le.mpr ⟨by omega,by omega⟩

/-- Under the strict threshold two returns, each wholly in one run,
cannot cross in opposite directions between two heights. -/
theorem no_cross (ht : t^2+1 < 2*k) (hs : S.card ≤ k+t) {x y i j : ℕ}
    (h₁ : word z k x = word z k i) (h₂ : word z k y = word z k j)
    (he : word z k i = word z k j)
    (hx : ∀ d ∈ Icc x j, word z k d ∈ S) (hy : ∀ d ∈ Icc y i, word z k d ∈ S)
    (hxj : x < j) (hyi : y < i) (hi : height z x = height z i)
    (hj : height z y = height z j) : height z j ≤ height z i := by
  by_contra! h
  apply ht.not_ge
  refine sharpBinaryLoopLaw_proof z k t (by omega) S hs x j y i hxj hyi
    (h₁.trans he) ((h₁.trans he).trans h₂.symm) (h₂.trans he.symm) hx hy ?_ ?_
  · rw [height_diff hxj.le,hi]
    omega
  · rw [height_diff hyi.le,hj]
    omega

end RokickiConstant.MarkedMoments.Lag.Binary
