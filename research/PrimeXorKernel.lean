/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorKernelScore
import research.PrimeXorParity

/-! # Integrable physical weights preserve the exact support classification -/

open Filter Topology MeasureTheory
namespace RokickiConstant.PrimeXor
open GapWords DampedRace Kernel

theorem kernelTransferLaw_proof : kernelTransferLaw := by
  intro w hw hi S x
  have hs := hw.1.summable_of_integrableOn_Ioi_zero hi
    (fun t ht ↦ (hw.2 t (Set.mem_Ioi.mp ht).le).le)
  have he : physicalScore expWeight S x = orderScore S x := by
    funext N
    simp only [physicalScore,orderScore,exp_eq]
  rw [← he,score_iff S x hw hs,score_iff S x exp_admissible exp_sum]
  exact ⟨transfer hw exp_admissible exp_sum (statistic_nonneg S x) (statistic_le S x),
    transfer exp_admissible hw hs (statistic_nonneg S x) (statistic_le S x)⟩

theorem kernelOrderLaw_proof : kernelOrderLaw := by
  intro w hw hi S
  exact (forall_congr' fun x ↦ iff_congr Iff.rfl
    (kernelTransferLaw_proof w hw hi S x)).trans (orderLaw_proof S)

end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.kernelTransferLaw_proof
#print axioms RokickiConstant.PrimeXor.kernelOrderLaw_proof
