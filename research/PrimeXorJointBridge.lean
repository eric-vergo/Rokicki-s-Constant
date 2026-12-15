/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorNoFourTargets
import research.PrimeXorKernel

/-! # Combining the two ways a physical score can miss normality -/

open Filter Topology
namespace RokickiConstant.PrimeXor

theorem missingFour_of_comparison (h : noFourComparison) : missingFourLaw := by
  intro w hw S hs hd
  obtain ⟨x,hx,hb,ht⟩ := h w hw S hs
  apply parity_not_normal (by decide : 0 < 4) hb
  apply (hd _).mpr
  simpa only [sub_zero,sub_sub_cancel] using ((hd x).mp hx).sub ht

theorem joint_of_obstructions (h : divergenceLaw) (hf : missingFourLaw) : jointLaw := by
  intro w hw S
  refine ⟨fun hd ↦ ?_,fun ⟨hi,hs⟩ ↦ (kernelOrderLaw_proof w hw hi S).mpr hs⟩
  have hi : MeasureTheory.IntegrableOn w (Set.Ioi 0) := by
    by_contra hi
    by_cases he : ∃ q : ℕ, 0 < q ∧ 4*q ∈ S
    · obtain ⟨q,hq,hs⟩ := he
      obtain ⟨x,hx,hu⟩ := h w hw hi S q hq hs
      obtain ⟨N,hN,hn⟩ := (hu.and_eventually (((hd x).mp hx).eventually
        (gt_mem_nhds zero_lt_one))).exists
      exact hN.not_gt hn
    exact hf w hw S (fun q hq hs ↦ he ⟨q,hq,hs⟩) hd
  exact ⟨hi,(kernelOrderLaw_proof w hw hi S).mp hd⟩

end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.missingFour_of_comparison
#print axioms RokickiConstant.PrimeXor.joint_of_obstructions
