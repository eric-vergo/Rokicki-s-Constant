/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RothFinitenessTargets

/-! # Restoring denominator one in the unweighted test -/

open Real
namespace RokickiConstant.ThirdGrid

theorem rothFiniteness_of_ridout (h : RidoutAtTwo) : rothFiniteness := by
  intro x hx δ hδ
  let A : ℤ := ⌈|x| + 1⌉
  apply (((Set.finite_Icc (-A) A).image fun z : ℤ ↦ (z : ℚ)).union
    (h x hx δ hδ false)).subset
  intro r hr
  change |x - r| < 1 / (r.den:ℝ)^(2+δ) at hr
  by_cases hd : 1 < r.den
  · refine Or.inr ⟨hd, r.den_ne_zero, ?_⟩
    exact lt_of_le_of_lt (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))) hr
  have hd₁ : r.den = 1 := by have := r.pos; omega
  have heq : (r.num:ℚ) = r := by simpa [hd₁] using r.num_div_den
  rw [hd₁, Nat.cast_one, Real.one_rpow, div_one, ← heq, Rat.cast_intCast] at hr
  have ha : |r.num| ≤ A := by
    have hl := abs_sub x (x - (r.num:ℝ))
    rw [sub_sub_cancel] at hl
    exact_mod_cast (hl.trans (add_le_add_right hr.le _)).trans (Int.le_ceil _)
  exact Or.inl ⟨r.num, abs_le.mp ha, heq⟩

theorem transcendental_of_rothOccurrence {x : ℝ} (h : rothFiniteness) (hp : rothOccurrence x) :
    Transcendental ℚ x := by
  obtain ⟨δ,hδ,hi⟩ := hp
  exact fun hx ↦ hi (h x hx δ hδ)

end RokickiConstant.ThirdGrid

#print axioms RokickiConstant.ThirdGrid.rothFiniteness_of_ridout
#print axioms RokickiConstant.ThirdGrid.transcendental_of_rothOccurrence
