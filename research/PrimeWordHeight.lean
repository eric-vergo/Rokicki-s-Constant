/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordVisitTargets

/-! # An integer height for the signed race among odd primes -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

noncomputable def height (i : ℕ) : ℤ :=
  ∑ j ∈ range i, if oddPrime j % 4 = 3 then -1 else 1

theorem height_real (i : ℕ) : (height i : ℝ) = Switch.lead i := by
  simp [height,Switch.lead,raceSign,apply_ite]

private theorem height_step (i : ℕ) :
    height i - 1 ≤ height (i+1) ∧ height (i+1) ≤ height i + 1 := by
  unfold height
  rw [Finset.sum_range_succ]
  split <;> omega

private theorem crossed (h : ℕ → ℤ) (hu : ∀ i, h (i+1) ≤ h i + 1)
    {a b : ℕ} (hab : a ≤ b) :
    Ico (h a) (h b) ⊆ (Ico a b).image h := by
  intro z hz
  rw [mem_Ico] at hz
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b hb ih =>
    by_cases hlt : z < h b
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp (ih ⟨hz.1,hlt⟩)
      exact mem_image.mpr ⟨i,mem_Ico.mpr (by rw [mem_Ico] at hi; omega),rfl⟩
    · exact mem_image.mpr ⟨b,mem_Ico.mpr (by omega),by have := hu b; omega⟩

theorem height_span {a b : ℕ} (hab : a ≤ b) :
    |Switch.lead b - Switch.lead a| ≤ (((Ico a b).image height).card:ℝ) := by
  rw [← height_real,← height_real,← Int.cast_sub,← Int.cast_abs]
  suffices |height b - height a| ≤ (((Ico a b).image height).card:ℤ) by exact_mod_cast this
  have up := card_le_card (crossed height (fun i ↦ (height_step i).2) hab)
  have dn := card_le_card (crossed (fun i ↦ -height i)
    (fun i ↦ by have := (height_step i).1; omega) hab)
  have hm : ((Ico a b).image (fun i ↦ -height i)).card ≤ ((Ico a b).image height).card := by
    simpa only [image_image,Function.comp_def] using
      (card_image_le (s := (Ico a b).image height) (f := Neg.neg))
  rw [Int.card_Ico] at up dn
  exact abs_le.mpr ⟨by omega,by omega⟩

theorem height_bound {i : ℕ} {E : ℝ} (h : |Switch.lead i| ≤ E) :
    height i ∈ Icc (-(⌊E⌋₊:ℤ)) ⌊E⌋₊ := by
  have hn : (height i).natAbs ≤ ⌊E⌋₊ := by
    apply Nat.le_floor
    simpa [height_real] using h
  rw [mem_Icc]
  omega

end RokickiConstant.MarkedMoments.Lag.Words
