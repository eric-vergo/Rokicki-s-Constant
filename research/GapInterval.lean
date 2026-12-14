/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapIntervalTargets

/-! # Reassigning binary lifts preserves a full interval of sums -/

open Filter Finset
namespace RokickiConstant.GapModel
open ErdosMultiscale ErdosPrimeSeries

theorem summable_term {x : ℕ → ℕ} (hx : ∀ i, x i ≤ 2*primes i) : Summable (term x) := by
  refine Summable.of_nonneg_of_le (fun i ↦ by unfold term; positivity) (fun i ↦ ?_)
    (summable_primeSeries.mul_left 2)
  rw [term, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hx i) (by positivity)

theorem term_le_tail {r : ℕ → ℕ} (hr : Monotone r) (hs : Summable (term r)) (n : ℕ) :
    term r n ≤ ∑' k, term r (k+(n+1)) := by
  have hg := hasSum_geometric_two' (term r n)
  rw [← hg.tsum_eq]
  refine hg.summable.tsum_le_tsum (fun k ↦ ?_) ((summable_nat_add_iff (n+1)).mpr hs)
  unfold term
  rw [div_div, div_div, show (2 : ℝ)^(n+1) * (2*2^k) = 2^(k+(n+1)+1) by ring]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hr (by omega))) (by positivity)

theorem intervalLaw_proof : intervalLaw := by
  classical
  intro P z r hz hr hm hp hreal
  have hs := summable_term hr
  have ht (n : ℕ) : 0 ≤ term r n := by unfold term; positivity
  obtain ⟨i, hi⟩ := hp
  have hpos := hs.tsum_pos ht i (by unfold term; positivity)
  let a := ∑' n, term z n
  refine ⟨a, a + ∑' n, term r n, lt_add_of_pos_right _ hpos, fun y hy ↦ ?_⟩
  obtain ⟨s, hsum⟩ := exists_hasSum_indicator (y := y-a) ht hs (term_le_tail hm hs)
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  let d : ℕ → ℕ := fun j ↦ if j ∈ s then 1 else 0
  obtain ⟨x, hx, hu, he⟩ := hreal d (fun j ↦ by unfold d; split <;> omega)
  have ht' : HasSum (term (fun j ↦ z j + r j * d j)) y := by
    convert (summable_term hz).hasSum.add hsum using 1
    · funext j
      by_cases hj : j ∈ s <;> simp [term, d, hj, add_div]
    · unfold a
      ring
  refine ⟨x, hx, ?_⟩
  have hx' := (summable_term hu).hasSum
  rw [← tendsto_nhds_unique_of_frequently_eq hx'.tendsto_sum_nat ht'.tendsto_sum_nat he]
  exact hx'

end RokickiConstant.GapModel
