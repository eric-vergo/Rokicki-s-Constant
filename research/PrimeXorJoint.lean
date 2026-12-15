/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorJointBridge
import research.PrimeXorLocalRows
import research.PrimeXorFair
import research.PrimeXorDivergence

/-! # Joint classification of physical weights and surviving sign orders -/

open Finset Filter Topology MeasureTheory
namespace RokickiConstant.PrimeXor
open LocalSigns

theorem noFourComparison_proof : noFourComparison := by
  intro w hw S hs
  obtain ⟨Ω,m,μ,X,hμ,h⟩ := exists_fair
  let Y L n ω := rowValue w S L n (X ω)
  have hu := Grid.rowLaw_proof μ Y (4*w 0) (mul_nonneg (by norm_num) (hw.2 0 le_rfl).le)
    (fun L n ↦ (row_local w hs L n).measurable h) (fun L n ω ↦ row_bound hw hs L n (X ω))
    (fun L m n hmn ↦ (row_local w hs L m).orthogonal (row_local w hs L n) h hmn)
  obtain ⟨ω,hx,hb,ht⟩ := (h.normal.and ((h.blocks (s := 4) (by decide)).and hu)).exists
  exact ⟨X ω,hx,hb,ht.congr fun N ↦ (row_eq w S (X ω) N).symm⟩

theorem missingFourLaw_proof : missingFourLaw := missingFour_of_comparison noFourComparison_proof

theorem jointLaw_proof : jointLaw :=
  joint_of_obstructions divergenceLaw_proof missingFourLaw_proof

end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.noFourComparison_proof
#print axioms RokickiConstant.PrimeXor.missingFourLaw_proof
#print axioms RokickiConstant.PrimeXor.jointLaw_proof
