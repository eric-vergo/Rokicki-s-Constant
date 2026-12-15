/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseFourTargets

/-! # A sharp length test for the phase-free absolute defect bound -/

namespace RokickiConstant.CrossBase.Sync

set_option maxHeartbeats 3000000 in
private theorem finite_extensions :
    ∀ x : Fin 64, ∃ k : Fin 4, ∃ p : Fin 2,
      let y := if p.val = 0 then x.val + 64 * k.val
        else 2 * x.val + k.val % 2 + 128 * (k.val / 2)
      y < 256 ∧ (∀ j : Fin 6, word8 y (p.val + j.val) = x.val / 2 ^ j.val % 2) ∧
        ∀ i : Fin 4, |defect (word8 y) i.val| ≤ 1 := by
  decide +kernel

/-- No six-bit block alone violates the absolute defect test at
both parities, even allowing the test to inspect every crossing window. -/
theorem sixBitExtensions_proof : sixBitExtensions := by
  intro x
  obtain ⟨k, p, h⟩ := finite_extensions x
  let y := if p.val = 0 then x.val + 64 * k.val
    else 2 * x.val + k.val % 2 + 128 * (k.val / 2)
  refine ⟨⟨y, h.1⟩, p, h.2.1, ?_⟩
  intro i
  have he (r : ℕ) : word8 y (2 * i + r) = word8 y (2 * (i % 4) + r) := by
    unfold word8
    rw [show (2 * i + r) % 8 = (2 * (i % 4) + r) % 8 by omega]
  have hl : defect (word8 y) i = defect (word8 y) (i % 4) := by
    have he₀ := he 0
    simp only [add_zero] at he₀
    unfold defect state
    rw [show 2 * (i + 1) = 2 * i + 2 by omega,
      show 2 * (i % 4 + 1) = 2 * (i % 4) + 2 by omega,
      Nat.add_assoc (2 * i) 2 1, Nat.add_assoc (2 * i) 2 2,
      he₀, he 1, he 2, he (2 + 1), he (2 + 2)]
  change |defect (word8 y) i| ≤ 1
  rw [hl]
  exact h.2.2 ⟨i % 4, by omega⟩

end RokickiConstant.CrossBase.Sync

#print axioms RokickiConstant.CrossBase.Sync.sixBitExtensions_proof
