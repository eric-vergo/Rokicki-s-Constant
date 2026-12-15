/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseOddDifference
import research.CrossBaseThirdCollision

/-! # Four predecessor steps force a fifteenths intercept -/

namespace RokickiConstant.CrossBase.CoprimeGrid

/-- Subtract two edges to move a binary grid difference to a sparse grid difference. -/
theorem transfer {x y c : ℝ} {s : ℤ} {u v : ℕ → ℕ} {L : ℕ}
    (hs : s = 1 ∨ s = -1) (hg : GridAt L (x - y))
    (hu : IntCongr (3 * x) (c + s * expansionTail 4 u 0))
    (hv : IntCongr (3 * y) (c + s * expansionTail 4 v 0)) :
    GridAt L (expansionTail 4 u 0 - expansionTail 4 v 0) := by
  obtain ⟨m, hm⟩ := hg
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  refine ⟨s * (3 * m - (2 ^ L - 1) * (a - b)), ?_⟩
  rcases hs with rfl | rfl <;> push_cast at * <;> norm_num at * <;>
    linarith [congrArg (fun z : ℝ ↦ (2 ^ L - 1) * z) ha,
      congrArg (fun z : ℝ ↦ (2 ^ L - 1) * z) hb]

/-- Reading a sparse difference in binary halves its grid parameter. -/
theorem compress {u v : ℕ → ℕ} {L : ℕ} (hu : ∀ i, u i ≤ 1) (hv : ∀ i, v i ≤ 1)
    (hg : GridAt (2 * L) (expansionTail 4 u 0 - expansionTail 4 v 0)) :
    GridAt L (binaryTail u 0 - binaryTail v 0) := by
  obtain ⟨a, ha⟩ := hg
  rw [pow_mul] at ha
  norm_num at ha
  exact (signedDifferencePeriod hu hv ha).2

private theorem four_steps {d : ℕ → ℕ} {D L : ℕ} {s : ℤ} {c : ℝ}
    (hs : s = 1 ∨ s = -1) (hL : Odd L) (hz : 0 ∈ State d D (2 * (2 * L)))
    (hp : ∀ x ∈ State d D (2 * (2 * L)), ∃ u ∈ State d D (2 * (2 * L)),
      u ∈ Set.Ioo 0 1 ∧ Edge 4 (2 * (2 * L)) 3 s c u x) :
    ∃ a : ℤ, 15 * c = a := by
  obtain ⟨_, hx, hi, u, hu, pu, rfl, he⟩ := hp 0 hz
  obtain ⟨_, hy, hj, v, hv, pv, rfl, hf⟩ := hp _ hx
  obtain ⟨_, hz', hk, w, hw, pw, rfl, hg⟩ := hp _ hy
  obtain ⟨_, -, -, t, ht, -, rfl, hh⟩ := hp _ hz'
  norm_num at he hf hg hh
  have g₁ : GridAt (2 * (2 * L)) (0 - binaryTail u 0) := by
    obtain ⟨m, hm⟩ := hx.2.1
    exact ⟨-m, by simp [hm]⟩
  have g₂ := compress hu hv (transfer hs g₁ (by simpa using he) hf)
  have g₃ := compress hv hw (transfer hs g₂ hf hg)
  have hwt := sparse_difference_zero hw ht hL (transfer hs g₃ hg hh)
  obtain ⟨b, hB⟩ := hg
  obtain ⟨a, hA⟩ := hh
  rw [← hwt] at hA
  have hvw : binaryTail v 0 = binaryTail w 0 := sub_eq_zero.mp
    (grid_eq_zero hL g₃ (by constructor <;> linarith [hj.1, hj.2, hk.1, hk.2])
      (n := b - a) (by push_cast; linarith))
  have hP : 0 < 2 * (2 * L) := by have := hL.pos; omega
  have hvw' := sparseTail_eq_of_binaryTail_eq_of_periodic (by decide : 3 ≤ 4)
    hP hv hw pv hj hvw
  rw [← hvw'] at hB
  obtain ⟨n, hn⟩ := he
  obtain ⟨m, hm⟩ := hf
  have huv := Third.thirdCollisionImpossible_proof u v _ s hP hs hu hv pu pv hi hj
    ⟨m - b, by push_cast; linarith⟩ ⟨m - n, by push_cast; linarith⟩
  have huv' := sparseTail_eq_of_binaryTail_eq_of_periodic (by decide : 3 ≤ 4)
    hP hu hv pu hi huv
  rw [← huv'] at hm
  obtain ⟨z, hz⟩ := (alternating_of_third hu hi (n := m - n) (by push_cast; linarith)).2
  refine ⟨-15 * n - s * z, ?_⟩
  push_cast
  linear_combination -15 * hn - (s : ℝ) * hz

set_option maxHeartbeats 600000 in
-- Elaborating the nested period scales in the predecessor argument exceeds the default budget.
/-- If a base-four period divides four times an odd number, the dyadic-scaled
intercept belongs to the fifteenths grid. -/
theorem oddQuarterPeriodRestriction_proof : oddQuarterPeriodRestriction := by
  intro d L t r hL hd h₀ h₁ hgrid hrel
  have hL' := hL.pos
  have hgrid' : ∃ A : ℤ, (2 : ℝ) ^ t * (2 ^ (2 * (2 * (2 * L))) - 1) * r = A := by
    rw [pow_mul, show 2 * (2 * L) = 4 * L by omega]
    norm_num
    exact hgrid
  obtain ⟨D, hD, hdvd, c, hg, hc⟩ := fixed_phase (by omega : 0 < 2 * (2 * (2 * L))) hgrid'
  obtain ⟨s, hs, hr⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (↑(3 : ℕ) : ℝ) * binaryTail d 0 = r + s * expansionTail (2 ^ 2) d 0 := by
    rcases hrel with h | h
    · exact ⟨-1, .inr rfl, by norm_num; linarith⟩
    · exact ⟨1, .inl rfl, by norm_num; linarith⟩
  have hz : 0 ∈ State d D (2 * (2 * L)) := ⟨⟨le_rfl, zero_lt_one⟩, ⟨0, by simp⟩,
    bilateral_zero_of_digit_runs hd h₀ h₁ hD D⟩
  obtain ⟨a, ha⟩ := four_steps hs hL hz (c := c) (by
    intro x hx
    obtain ⟨y, hy, hi, he⟩ := predecessor_in_grid hd (binaryTail_mem_Ioo_of_runs hd h₀ h₁)
      (by decide : 2 ≤ 2) (by decide : 0 < 3) (by omega : 0 < 2 * (2 * L))
      ((dvd_mul_left _ _).trans hdvd) hs hr hg hc hx
    exact ⟨y, hy, hi, he⟩)
  exact lift_fifteenths hgrid' hdvd hc ha

end RokickiConstant.CrossBase.CoprimeGrid

#print axioms RokickiConstant.CrossBase.CoprimeGrid.oddQuarterPeriodRestriction_proof
