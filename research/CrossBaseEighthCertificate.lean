/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseEighthMachine

/-! # Kernel checks of the origin and window searches -/

namespace RokickiConstant.CrossBase.Eighth

-- Kernel evaluations traverse many nested prefix and comparison decisions.
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Every consistent extension through six doublings has an even marker. -/
theorem starts_checked (neg : Bool) : starts neg = true := by
  cases neg <;>
    simp only [starts, states, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.all_cons, List.all_nil, Bool.and_eq_true] <;>
    repeat' first | apply And.intro | decide +kernel

/-- There is no marker at a multiple of eight. -/
theorem windows_checked (neg : Bool) : windows neg = true := by
  cases neg <;> rw [windows, show letters = [
      ⟨false, false, false⟩, ⟨false, false, true⟩, ⟨false, true, false⟩,
      ⟨false, true, true⟩,
      ⟨true, false, false⟩, ⟨true, false, true⟩, ⟨true, true, false⟩,
      ⟨true, true, true⟩] by rfl] <;>
    simp only [List.all_cons, List.all_nil, Bool.and_eq_true] <;>
    repeat' first | apply And.intro | decide +kernel

end RokickiConstant.CrossBase.Eighth

#print axioms RokickiConstant.CrossBase.Eighth.starts_checked
#print axioms RokickiConstant.CrossBase.Eighth.windows_checked
