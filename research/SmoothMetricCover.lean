/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.SmoothMetricTargets
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Hausdorff covers from a product of summable weights -/

open Filter Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology
namespace RokickiConstant.MixedPower

private theorem diameter_bound {d b z : ℝ} (hd : 0 < d) (hb : 0 ≤ b) :
    ediam {x : ℝ | |x - z| ^ d ≤ b} ^ d ≤ ENNReal.ofReal (2 ^ d * b) := by
  have hx (x : ℝ) (h : |x - z| ^ d ≤ b) : |x - z| ≤ b ^ d⁻¹ :=
    (Real.rpow_le_rpow_iff (by positivity) (by positivity) hd).mp (by
      rwa [Real.rpow_inv_rpow hb hd.ne'])
  have he : ediam {x : ℝ | |x - z| ^ d ≤ b} ≤ ENNReal.ofReal (2 * b ^ d⁻¹) := by
    apply ediam_le_of_forall_dist_le
    intro x h y h'
    rw [Real.dist_eq]
    linarith [abs_sub_le x z y, abs_sub_comm z y, hx x h, hx y h']
  refine (ENNReal.rpow_le_rpow he hd.le).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hd.le,
    Real.mul_rpow (by positivity) (by positivity), Real.rpow_inv_rpow hb hd.ne']

/-- A summable budget bounds the Hausdorff measure of every tail cover. -/
private theorem cover_ne_top (E : Set ℝ) {d : ℝ} (hd : 0 < d) (T : ℕ → Set ℝ)
    (B : ℕ → ℝ) (hB : Summable B) (ht : ∀ n, ediam (T n) ^ d ≤ ENNReal.ofReal (B n))
    (he : ∀ x ∈ E, ∀ N, ∃ i ≥ N, x ∈ T i) :
    μH[d] E ≠ ⊤ := by
  apply ne_of_lt
  refine lt_of_le_of_lt ?_ hB.tsum_ofReal_lt_top
  rw [hausdorffMeasure_apply]
  refine iSup₂_le fun r hr ↦ ?_
  have h0 := ENNReal.tendsto_ofReal hB.tendsto_atTop_zero
  rw [ENNReal.ofReal_zero] at h0
  have hr' : 0 < r ^ d := by
    simpa [ENNReal.zero_rpow_of_pos hd] using ENNReal.rpow_lt_rpow hr hd
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h0.eventually (gt_mem_nhds hr'))
  let U := fun i ↦ if N ≤ i then T i else ∅
  have hu : ∀ i, U i ⊆ T i := by
    intro i
    unfold U
    split <;> simp
  have hc : E ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := he x hx N
    exact Set.mem_iUnion.2 ⟨i, by simpa [U, hi] using hxi⟩
  have hdia : ∀ i, ediam (U i) ≤ r := by
    intro i
    unfold U
    split
    · next hi => exact ((ENNReal.rpow_lt_rpow_iff hd).mp ((ht i).trans_lt (hN i hi))).le
    · simp
  refine iInf_le_of_le U (iInf_le_of_le hc (iInf_le_of_le hdia ?_))
  exact tsum_le_tsum fun i ↦ iSup_le fun _ ↦
    (ENNReal.rpow_le_rpow (ediam_mono (hu i)) hd.le).trans (ht i)

/-- The same function may budget both coordinates. No independence is assumed. -/
theorem product_cover (E : Set ℝ) {d : ℝ} (hd : 0 < d) {f : ℕ → ℝ}
    (hf : Summable f) (hf₀ : 0 ≤ f)
    (he : ∀ x ∈ E, ∃ᶠ D : ℕ in atTop, ∃ a : ℕ, |x - a / (D : ℝ)| ^ d ≤ f a * f D) :
    μH[d] E ≠ ⊤ := by
  let T := fun i : ℕ ↦ {x : ℝ | |x - (Nat.unpair i).1 / ((Nat.unpair i).2 : ℝ)| ^ d ≤
    f (Nat.unpair i).1 * f (Nat.unpair i).2}
  have hs := ((hf.mul_of_nonneg hf hf₀ hf₀).comp_injective
    Nat.pairEquiv.symm.injective).mul_left ((2 : ℝ) ^ d)
  refine cover_ne_top E hd T _ hs (fun i ↦ diameter_bound hd (mul_nonneg (hf₀ _) (hf₀ _))) ?_
  intro x hx N
  obtain ⟨D, ⟨a, ha⟩, hD⟩ := ((he x hx).and_eventually (eventually_ge_atTop N)).exists
  exact ⟨Nat.pair a D, hD.trans (Nat.right_le_pair _ _), by simpa [T] using ha⟩

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.product_cover
