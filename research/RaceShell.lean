/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RaceLowerBound
import research.RaceShellTargets

/-! # Lower energy bounds inside prime-index shells -/

open Finset Filter Topology

namespace RokickiConstant.MarkedMoments

/-- The test estimates on a shell imply the full eventual lower bound. -/
theorem shellEnergy_eventually_gt (H : ℕ → ℕ) (h : shellTestInput H)
    (c : ℝ) (hc : c < 1 / 2) :
    ∀ᶠ n in atTop, c < shellEnergy n (H n) / (H n * (n : ℝ)) := by
  obtain ⟨θ, hθ, hθ'⟩ := exists_between (max_lt hc (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨D, b, u, v, hD, hb, hm, hs⟩ := h θ ((le_max_right _ _).trans_lt hθ) hθ'
  let M := fun n ↦ twistedModel (H n) (D n) (b n)
  have he : Tendsto (fun n ↦ M n - D n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ twistedModel_error _ _ _)
      (by simpa using hb.const_mul 2)
  have hM : Tendsto M atTop (𝓝 θ) := by
    simpa only [sub_add_cancel, zero_add] using he.add hD
  have ht := ((hm.add hM).const_mul 2).sub (hs.add hM)
  simp only [M, sub_add_cancel, zero_add, show 2 * θ - θ = θ by ring] at ht
  filter_upwards [ht.eventually (lt_mem_nhds ((le_max_left _ _).trans_lt hθ))] with n hn
  apply hn.trans_le
  unfold shellEnergy
  rw [← mul_div_assoc, ← sub_div, mul_sum, ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  nlinarith [sq_nonneg (shellLead n (H n) x - v n x), sq_nonneg (u n x)]

theorem shellTransferLaw_proof : shellTransferLaw := by
  intro h A
  filter_upwards [shellEnergy_eventually_gt _ (h A) (1 / 4) (by norm_num),
    eventually_gt_atTop 0] with n hn hn0
  dsimp only
  have hl := (lt_div_iff₀ (by positivity)).mp hn
  linarith

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.shellTransferLaw_proof
