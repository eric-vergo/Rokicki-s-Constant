/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RidoutScale

/-! # A one-place numerator or denominator test for real algebraic numbers -/

open Real Finset Filter
namespace RokickiConstant.ThirdGrid
open MixedPower

private def pair (r : ℚ) (i : ℕ) : ℤ := if i = 0 then r.num else r.den

private def good (x δ : ℝ) (side : Bool) (r : ℚ) : Prop :=
  1 < r.den ∧ valuationEntry side r ≠ 0 ∧
    |x - r| / (2 : ℝ) ^ (valuationEntry side r).factorization 2 < 1 / (r.den : ℝ) ^ (2+δ)

private theorem ratio {r : ℚ} {b : ℕ → ℚ} (hb : ∃ j ∈ ({0,1} : Finset ℕ), b j ≠ 0)
    (hf : form {0,1} b (pair r) = 0) : r = -(b 1) / b 0 := by
  have hd : (r.den:ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hh : b 0 * (r.num:ℚ) + b 1 * r.den = 0 := by
    simp [form,pair] at hf
    exact_mod_cast hf
  have hb₀ : b 0 ≠ 0 := by
    intro hz
    have hb₁ : b 1 = 0 := by simpa [hz, hd] using hh
    simp [hz,hb₁] at hb
  rw [← r.num_div_den, div_eq_div_iff hd hb₀]
  linarith

private theorem finite_cutoff {x δ : ℝ} {side : Bool} (hδ : 0 < δ) (N : ℕ) :
    {r : ℚ | good x δ side r ∧ r.den ≤ N}.Finite := by
  let A : ℤ := ⌈(2*|x|+1)*N⌉
  apply (((Set.finite_Icc (-A) A).prod (Set.finite_Iic N)).image
    (fun p : ℤ × ℕ ↦ (p.1 : ℚ) / p.2)).subset
  intro r ⟨⟨hd,_,he⟩,hn⟩
  have hu := (scale_two hδ hd he).2.2.1
  have ha : |r.num| ≤ A := by
    exact_mod_cast (hu.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hn) (by positivity))).trans (Int.le_ceil _)
  exact ⟨(r.num,r.den),⟨abs_le.mp ha,hn⟩,r.num_div_den⟩

private theorem finite_pivot (h : oneFormSubspace) {x δ : ℝ} {side : Bool}
    (hx : IsAlgebraic ℚ x) (hx₀ : x ≠ 0) (hδ : 0 < δ) (i : ℕ) (hi : i ∈ ({0,1} : Finset ℕ)) :
    {r : ℚ | good x δ side r ∧ ∀ j ∈ ({0,1} : Finset ℕ),
      |(pair r j:ℝ)| ≤ |(pair r i:ℝ)|}.Finite := by
  let η := min (δ/2) (1/2)
  have hη : 0 < η := by unfold η; positivity
  have hu : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hl : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  let L (j : ℕ) : ℝ := if j = 0 then -1 else x
  have hL (j : ℕ) : IsAlgebraic ℚ (L j) := by unfold L; split; exact isAlgebraic_one.neg; exact hx
  have hLi : L i ≠ 0 := by unfold L; split <;> simp [hx₀]
  obtain ⟨M,T,hT,hnz,ht⟩ := h {2} (by simp [Nat.prime_two]) {0,1} i hi L (fun j _ ↦ hL j) hLi η hη hu
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hn.eventually_ge_atTop M).and
    (((tendsto_rpow_atTop (sub_pos.mpr hl)).comp hn).eventually_ge_atTop (2*|x|+1)))
  apply ((finite_cutoff (x := x) (side := side) hδ N).union
    (hT.image fun b ↦ -(b 1) / b 0)).subset
  intro r ⟨hg,hm⟩
  by_cases hsmall : r.den ≤ N
  · exact Or.inl ⟨hg,hsmall⟩
  obtain ⟨hd,_,he⟩ := hg
  obtain ⟨ha,_,ha₁,he'⟩ := scale_two hδ hd he
  have hd₀ : (0:ℝ) < r.den := by exact_mod_cast r.pos
  have hmax : (r.den:ℝ) ≤ |(pair r i:ℝ)| := by
    simpa [pair, abs_of_pos hd₀] using hm 1 (by simp)
  obtain ⟨hM,hc⟩ := hN r.den (by omega)
  have ha' : |(r.num:ℝ)| / (r.den:ℝ)^δ ≤ |(pair r i:ℝ)|^(1-η) := by
    refine le_trans ?_ (rpow_le_rpow hd₀.le hmax (sub_nonneg.mpr hu.le))
    rw [div_le_iff₀ (by positivity), ← rpow_add hd₀, show 1-η+δ = (δ-η)+1 by ring,
      rpow_add hd₀, rpow_one]
    exact ha₁.trans (mul_le_mul_of_nonneg_right hc hd₀.le)
  obtain ⟨b,hb,hf⟩ := ht (pair r) (by simp [pair,ha,r.den_ne_zero]) hm (hM.trans hmax) (by
    simpa [pair, L, sub_eq_add_neg, add_comm] using he'.trans ha')
  exact Or.inr ⟨b,hb,(ratio (hnz _ hb) hf).symm⟩

theorem ridoutOfSubspace_proof : ridoutOfSubspace := by
  intro h x hx δ hδ side
  change {r | good x δ side r}.Finite
  by_cases hz : x = 0
  · exact Set.finite_empty.subset fun r hr ↦
      ((scale_two hδ hr.1 hr.2.2).2.1 hz).elim
  apply ((finite_pivot (side := side) h hx hz hδ 0 (by simp)).union
    (finite_pivot (side := side) h hx hz hδ 1 (by simp))).subset
  intro r hr
  rcases le_total |(pair r 1:ℝ)| |(pair r 0:ℝ)| with hle | hle
  · exact Or.inl ⟨hr,by simp [hle]⟩
  · exact Or.inr ⟨hr,by simp [hle]⟩

end RokickiConstant.ThirdGrid

#print axioms RokickiConstant.ThirdGrid.ridoutOfSubspace_proof
