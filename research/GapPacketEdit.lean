/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapCharge

/-! # Sum the influence of each gap over all tested starts -/

open Finset
namespace RokickiConstant.GapCarry

theorem local_edit (g h : ℕ → ℕ) (b n L : ℕ) :
    |packetSignal g b n L - packetSignal h b n L| ≤
      ∑ j ∈ range L, charge (b * (g (n+j) - (h (n+j) : ℝ))) j := by
  unfold packetSignal
  refine (circle_sub _ _).trans ?_
  rw [← sum_sub_distrib]
  simp_rw [← sub_div, ← mul_sub]
  exact circle_sum _ _

theorem accumulate_edit (f : ℕ → ℝ) (N L : ℕ) :
    ∑ n ∈ Ico N (2*N), ∑ j ∈ range L, charge (f (n+j)) j ≤
      ∑ i ∈ Ico N (2*N+L), ∑ j ∈ range L, charge (f i) j := by
  rw [sum_comm, sum_comm (s := Ico N (2*N+L))]
  refine sum_le_sum fun j hj ↦ ?_
  have hu : ((Ico N (2*N)).image (· + j)) ⊆ Ico N (2*N+L) := by
    intro i hi
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hi
    have := mem_Ico.mp hn
    have := mem_range.mp hj
    exact mem_Ico.mpr (by omega)
  have hl := sum_le_sum_of_subset_of_nonneg (f := fun i ↦ charge (f i) j) hu
    (fun _ _ _ ↦ abs_nonneg _)
  rwa [sum_image (fun _ _ _ _ he ↦ Nat.add_right_cancel he)] at hl

theorem packetEditLaw_proof : packetEditLaw := by
  intro g h b N L K hb
  refine (sum_le_sum (fun n _ ↦ local_edit g h b n L)).trans ?_
  refine (accumulate_edit (fun i ↦ b * (g i - (h i : ℝ))) N L).trans ?_
  rw [sum_filter]
  refine sum_le_sum fun i hi ↦ ?_
  split
  · exact charge_bound (hb i hi) L
  · rename_i he
    simp [not_ne_iff.mp he, charge, circleDist]

end RokickiConstant.GapCarry
