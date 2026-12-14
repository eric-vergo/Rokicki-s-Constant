/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.SkipPairUpper

/-! # Reduction to short strips separated in prime height -/

open Real Finset Filter Topology

namespace RokickiConstant.GapWords

/-- Restricting a dense family to short strips costs a vanishing fraction. -/
theorem exists_short_subfamily {S : ℕ → Finset ℕ} (hs : ∀ j, S j ⊆ range (2 ^ j))
    (hr : Tendsto (fun j ↦ ((2 : ℝ) ^ j - (S j).card) / 2 ^ j) atTop (𝓝 0)) :
    ∃ U : ℕ → Finset ℕ, (∀ j, U j ⊆ S j) ∧ (∀ j, ∀ m ∈ U j, shortStrip j m) ∧
      Tendsto (fun j ↦ ((2 : ℝ) ^ j - (U j).card) / 2 ^ j) atTop (𝓝 0) := by
  let B (j : ℕ) := (range (2 ^ j)).filter fun m ↦ oddPrime m + j ^ 3 < oddPrime (m + 2 * j)
  let U (j : ℕ) := S j \ B j
  have hu (j : ℕ) : U j ⊆ S j := sdiff_subset
  refine ⟨U, hu, ?_, ?_⟩
  · intro j m hm
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hm
    exact le_of_not_gt fun h ↦ hn (mem_filter.mpr ⟨hs j hm, h⟩)
  have ht := hr.add (tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ)) (a := 32))
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · refine Eventually.of_forall fun j ↦ div_nonneg (sub_nonneg.mpr ?_) (by positivity)
    exact_mod_cast (card_le_card ((hu j).trans (hs j))).trans_eq (card_range _)
  filter_upwards [eventually_ge_atTop 2] with j hj
  have hb : ((B j).card : ℝ) / 2 ^ j ≤ 32 / j := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast longStrip_bound j hj
  have hc : ((S j).card : ℝ) ≤ (U j).card + ((B j).card : ℝ) := by
    exact_mod_cast (card_le_card (show S j ⊆ U j ∪ B j by unfold U; grind)).trans
      (card_union_le _ _)
  refine le_trans ?_ (add_le_add le_rfl hb)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- At exponential precision, nearby starts can be restored for any relation. -/
theorem stripDyadic.restore {R : ℕ → ℕ → ℕ → Prop} (h : stripDyadic R) :
    ∃ S : ℕ → Finset ℕ, (∀ j, S j ⊆ range (2 ^ j)) ∧
      (∀ j, ∀ m ∈ S j, shortStrip j m) ∧
      Tendsto (fun j ↦ ((2 : ℝ) ^ j - (S j).card) / 2 ^ j) atTop (𝓝 0) ∧
      ∀ c : ℝ, 0 < c → ∀ᶠ j : ℕ in atTop, pairCount (S j) (R j) ≤ 2 ^ j * exp (c * j) := by
  obtain ⟨S, hs, hu, hr, hb⟩ := h
  refine ⟨S, hs, hu, hr, fun c hc ↦ ?_⟩
  have ht := (tendsto_exp_mul_div_rpow_atTop 3 _ (half_pos hc)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hb _ (half_pos hc), ht.eventually_ge_atTop 3, eventually_gt_atTop 0]
    with j hj htj hpos
  simp only [Function.comp_apply, rpow_ofNat] at htj
  have he := (le_div_iff₀ (by positivity : 0 < (j : ℝ) ^ 3)).mp htj
  have hp : 1 ≤ (j : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hpos)
  have h2 : 2 ≤ exp (c / 2 * j) := by linarith
  have hn : ((S j).card : ℝ) ≤ 2 ^ j := by
    exact_mod_cast (card_le_card (hs j)).trans_eq (card_range _)
  have hb' : 2 * (j : ℝ) ^ 3 + 1 ≤ exp (c / 2 * j) := by linarith
  refine (pairCount_le_stripPairs j (S j) (R j)).trans
    ((add_le_add hj (mul_le_mul hn hb' (by positivity) (by positivity))).trans ?_)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show exp (c * j) = exp (c / 2 * j) * exp (c / 2 * j) by
    rw [← exp_add]; congr 1; ring]
  nlinarith

theorem stripDyadic_iff_trimmedDyadic :
    stripDyadic exactMatch ↔ trimmedDyadic (fun i ↦ (rokickiDigit i : Bit)) := by
  constructor
  · intro h
    obtain ⟨S, hs, _, hr, hb⟩ := h.restore
    exact ⟨S, hs, hr, by simpa only [pairCount_exactMatch] using hb⟩
  rintro ⟨S, hs, hr, hb⟩
  obtain ⟨U, hu, hm, ht⟩ := exists_short_subfamily hs hr
  refine ⟨U, fun j ↦ (hu j).trans (hs j), hm, ht, fun c hc ↦ ?_⟩
  filter_upwards [hb c hc] with j hj
  rw [← pairCount_exactMatch] at hj
  exact (stripPairs_le_pairCount _ _ _).trans
    ((pairCount_mono (hu j) (fun _ _ _ _ h ↦ h)).trans hj)

/-- A conditional normality theorem using only separated short prime strips. -/
theorem isNormal_rokickiConstant_of_stripDyadic
    (h : stripDyadic exactMatch) : rokickiConstant.IsNormal 2 :=
  isNormal_rokickiConstant_of_trimmedDyadic (stripDyadic_iff_trimmedDyadic.mp h)

end RokickiConstant.GapWords

#print axioms RokickiConstant.GapWords.longStrip_bound
#print axioms RokickiConstant.GapWords.stripDyadic_iff_trimmedDyadic
#print axioms RokickiConstant.GapWords.isNormal_rokickiConstant_of_stripDyadic
