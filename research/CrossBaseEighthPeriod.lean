/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseEighthCollision
import research.CrossBaseQuarterPeriod

/-! # Five predecessor steps force a fifteenths intercept -/

namespace RokickiConstant.CrossBase.CoprimeGrid

private theorem compress_both {u v : ℕ → ℕ} {L : ℕ}
    (hu : ∀ i, u i ≤ 1) (hv : ∀ i, v i ≤ 1)
    (hg : GridAt (2 * L) (expansionTail 4 u 0 - expansionTail 4 v 0)) :
    Function.Periodic (fun j ↦ (u j : ℤ) - v j) L ∧
    GridAt L (binaryTail u 0 - binaryTail v 0) := by
  obtain ⟨a, ha⟩ := hg
  rw [pow_mul] at ha
  norm_num at ha
  exact signedDifferencePeriod hu hv ha

set_option maxHeartbeats 700000 in
-- The five predecessor witnesses carry nested grids and both signed readings.
/-- The signed differences acquire periods 4L, 2L and L. The final two
readings agree by the odd-grid lemma, giving the two coupled congruences. -/
private theorem five_steps {d : ℕ → ℕ} {D L : ℕ} {s : ℤ} {c : ℝ}
    (hs : s = 1 ∨ s = -1) (hL : Odd L) (hz : 0 ∈ State d D (2 * (2 * (2 * L))))
    (hp : ∀ x ∈ State d D (2 * (2 * (2 * L))), ∃ u ∈ State d D (2 * (2 * (2 * L))),
      u ∈ Set.Ioo 0 1 ∧ Edge 4 (2 * (2 * (2 * L))) 3 s c u x) :
    ∃ a : ℤ, 15 * c = a := by
  obtain ⟨_, hx, hi, w, hw, pw, rfl, he⟩ := hp 0 hz
  obtain ⟨_, hy, hj, u, hu, pu, rfl, hf⟩ := hp _ hx
  obtain ⟨_, hz', hk, v, hv, pv, rfl, hg⟩ := hp _ hy
  obtain ⟨_, ht', hl, t, ht, _, rfl, hh⟩ := hp _ hz'
  obtain ⟨_, -, -, a, ha, -, rfl, ha'⟩ := hp _ ht'
  norm_num at he hf hg hh ha'
  have g₁ : GridAt (2 * (2 * (2 * L))) (binaryTail w 0 - 0) := by
    rw [sub_zero]
    exact hx.2.1
  have g₂ := compress hu hw (transfer hs g₁ hf (by simpa using he))
  obtain ⟨hp', g₃⟩ := compress_both hv hu (transfer hs g₂ hg hf)
  have g₄ := compress ht hv (transfer hs g₃ hh hg)
  have hat := sparse_difference_zero ha ht hL (transfer hs g₄ ha' hh)
  obtain ⟨b, hB⟩ := hh
  obtain ⟨k, hK⟩ := ha'
  rw [hat] at hK
  have htv : binaryTail t 0 = binaryTail v 0 := sub_eq_zero.mp
    (grid_eq_zero hL g₄ (by constructor <;> linarith [hk.1, hk.2, hl.1, hl.2])
      (n := k - b) (by push_cast; linarith))
  have hP : 0 < 2 * (2 * (2 * L)) := by have := hL.pos; omega
  have hvt := sparseTail_eq_of_binaryTail_eq_of_periodic (by decide : 3 ≤ 4)
    hP hv ht pv hk htv.symm
  rw [← hvt] at hB
  obtain ⟨n, hn⟩ := he
  obtain ⟨m, hm⟩ := hf
  obtain ⟨j, hj'⟩ := hg
  have hwv := Eighth.coupledCollision_proof w u v _ L s hP hL hs hw hu hv pw pu pv hi hj hk hp'
    ⟨j - b, by push_cast; linarith⟩ ⟨b - n, by push_cast; linarith⟩
    ⟨b - m, by push_cast; linarith⟩
  have hwv' := sparseTail_eq_of_binaryTail_eq_of_periodic (by decide : 3 ≤ 4)
    hP hw hv pw hi hwv
  rw [← hwv'] at hB
  obtain ⟨z, hz⟩ := (alternating_of_third hw hi (n := b - n) (by push_cast; linarith)).2
  refine ⟨-15 * n - s * z, ?_⟩
  push_cast
  linear_combination -15 * hn - (s : ℝ) * hz

set_option maxHeartbeats 700000 in
-- Elaborating the nested period scales in the predecessor argument exceeds the default budget.
/-- If a base-four period divides eight times an odd number, the dyadic-scaled
intercept belongs to the fifteenths grid. -/
theorem oddEighthPeriodRestriction_proof : oddEighthPeriodRestriction := by
  intro d L t r hL hd h₀ h₁ hgrid hrel
  have hL' := hL.pos
  have hgrid' : ∃ A : ℤ, (2 : ℝ) ^ t * (2 ^ (2 * (2 * (2 * (2 * L)))) - 1) * r = A := by
    rw [pow_mul, show 2 * (2 * (2 * L)) = 8 * L by omega]
    norm_num
    exact hgrid
  obtain ⟨D, hD, hdvd, c, hg, hc⟩ := fixed_phase (by omega : 0 < 2 * (2 * (2 * (2 * L)))) hgrid'
  obtain ⟨s, hs, hr⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (↑(3 : ℕ) : ℝ) * binaryTail d 0 = r + s * expansionTail (2 ^ 2) d 0 := by
    rcases hrel with h | h
    · exact ⟨-1, .inr rfl, by norm_num; linarith⟩
    · exact ⟨1, .inl rfl, by norm_num; linarith⟩
  have hz : 0 ∈ State d D (2 * (2 * (2 * L))) := ⟨⟨le_rfl, zero_lt_one⟩, ⟨0, by simp⟩,
    bilateral_zero_of_digit_runs hd h₀ h₁ hD D⟩
  obtain ⟨a, ha⟩ := five_steps hs hL hz (c := c) (by
    intro x hx
    obtain ⟨y, hy, hi, he⟩ := predecessor_in_grid hd (binaryTail_mem_Ioo_of_runs hd h₀ h₁)
      (by decide : 2 ≤ 2) (by decide : 0 < 3) (by omega : 0 < 2 * (2 * (2 * L)))
      ((dvd_mul_left _ _).trans hdvd) hs hr hg hc hx
    exact ⟨y, hy, hi, he⟩)
  exact lift_fifteenths hgrid' hdvd hc ha

end RokickiConstant.CrossBase.CoprimeGrid

#print axioms RokickiConstant.CrossBase.CoprimeGrid.oddEighthPeriodRestriction_proof
