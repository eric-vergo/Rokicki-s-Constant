/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapSpreadTargets

/-! # Long-gap concentration forced by a rational weighted prime sum -/

open Finset
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

private theorem partition_sum (N L : ℕ) (f : ℕ → ℝ) :
    ∑ s ∈ range (2^L), ∑ i ∈ visits N L s, f i = ∑ i ∈ Ico N (2*N), f i := by
  unfold visits
  exact sum_fiberwise_of_maps_to (g := fun i ↦ signature i L)
    (fun i _ ↦ mem_range.mpr (Nat.mod_lt _ (by positivity))) f

theorem spreadLaw_proof : spreadLaw := by
  intro q hq N L a η ha he
  obtain ⟨t,ht,hu⟩ := thresholdCutoffLaw_proof q hq N L q.den le_rfl
  let M := max (η / a) (q.den / (2:ℝ)^L)
  have hm : 0 ≤ M := le_trans (by positivity : 0 ≤ η / a) (le_max_left _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hm)
  unfold thresholdCost
  rw [← partition_sum N L, mul_sum]
  refine sum_le_sum fun s _ ↦ ?_
  let w (i : ℕ) := if t (signature i L) < (blockNumerator (i+L) 1 : ℝ) / 2
    then (2:ℝ)^L / q.den else 0
  change _ ≤ M * ∑ i ∈ visits N L s, (t (signature i L) + w i)
  rw [mul_sum]
  rcases le_or_gt a (t s) with h|h
  · refine (min_le_left _ _).trans ?_
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi ↦ ?_
    rw [(mem_filter.mp hi).2]
    have h₁ : η ≤ M * a := (div_le_iff₀ ha).mp (le_max_left _ _)
    exact h₁.trans (mul_le_mul_of_nonneg_left
      (h.trans (le_add_of_nonneg_right (by unfold w; split <;> positivity))) hm)
  · refine (min_le_right _ _).trans ?_
    unfold longHits
    refine sum_le_sum fun i hi ↦ ?_
    unfold w
    rw [(mem_filter.mp hi).2]
    split_ifs with h₁ h₂ h₂
    · have hq' : 0 < (q.den:ℝ) := by exact_mod_cast q.pos
      have hM : (q.den:ℝ) / 2^L ≤ M := le_max_right _ _
      have ht' : 1 ≤ M * (2^L / q.den) := by
        rw [← mul_div_assoc, le_div_iff₀ hq', one_mul]
        exact (div_le_iff₀ (by positivity)).mp hM
      exact ht'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (ht _)) hm)
    · exact (h₂ (h.trans h₁)).elim
    · exact mul_nonneg hm (add_nonneg (ht _) (by positivity))
    · exact mul_nonneg hm (add_nonneg (ht _) le_rfl)

theorem variationLaw_proof : variationLaw := by
  intro q hq N L hn a ha hh
  let H := hitTotal N L a
  let α := H / N
  have he : 0 ≤ α := div_nonneg hh.le (by positivity)
  have hsum : ∑ s ∈ range (2^L), α * (visits N L s).card = H := by
    have h := partition_sum N L (fun _ ↦ α)
    simp only [sum_const, nsmul_eq_mul, Nat.card_Ico, show 2*N-N=N by omega] at h
    simp_rw [mul_comm α]
    rw [h]
    exact mul_div_cancel₀ _ (by positivity)
  refine le_trans (le_of_eq ?_) (spreadLaw_proof q hq N L a α ha he)
  let p (s : ℕ) := α * (visits N L s).card
  have hm (s : ℕ) : 2 * min (p s) (longHits N L s a) =
      longHits N L s a + p s - |longHits N L s a - p s| := by
    rcases le_total (p s) (longHits N L s a) with h|h
    · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  have hu := sum_congr (s₁ := range (2^L)) rfl (fun s _ ↦ hm s)
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib] at hu
  change ∑ s ∈ range (2^L), p s = H at hsum
  rw [hsum] at hu
  change H * (1 - (∑ s ∈ range (2^L), |longHits N L s a - p s|) / (2*H)) =
    ∑ s ∈ range (2^L), min (p s) (longHits N L s a)
  have hp : 0 < H := hh
  have htotal : ∑ s ∈ range (2^L), longHits N L s a = H := rfl
  rw [htotal] at hu
  field_simp
  linarith

end RokickiConstant.GapCarry
