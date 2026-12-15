/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseFourTargets

/-! # The four parity-independent words and an aligned signed test -/

namespace RokickiConstant.CrossBase.Sync

variable {d : ℕ → ℕ} {s : ℤ} {t : ℕ}

theorem no_four (hd : ∀ i, d i ≤ 1) (hs : s = 1 ∨ s = -1)
    (hc : ∀ i, t ≤ 2 * i → correction d s i ∈ Set.Icc 0 1) :
    ∀ j, fourWords d j → j < t := by
  intro j hj
  rcases hj with hj | hj
  · exact no_word hd hs hc j hj
  by_contra! ht
  by_cases hp : 2 ∣ j
  · obtain ⟨i, rfl⟩ := hp
    have h : -1 ≤ defect d i ∧ defect d i ≤ 1 := by
      have h₀ := hc i ht
      rw [Set.mem_Icc, correction] at h₀
      have := hd i
      rcases hs with rfl | rfl <;> omega
    unfold defect state tag at h
    rw [show 2 * (i + 1) = 2 * i + 2 by omega] at h
    rcases hj with ⟨hx, hy, hu, hv, hw, -⟩ | ⟨hx, hy, hu, hv, hw, -⟩
    · simp [hx, hy, hu, hv, hw] at h
    · have h₀ := hd (2 * i)
      have h₁ := hd (2 * i + 1)
      have h₂ := hd (2 * i + 2)
      have h₃ := hd (2 * i + 3)
      have h₄ := hd (2 * i + 4)
      change 1 - d (2 * i) = 1 at hx
      change 1 - d (2 * i + 1) = 0 at hy
      change 1 - d (2 * i + 2) = 0 at hu
      change 1 - d (2 * i + 3) = 0 at hv
      change 1 - d (2 * i + 4) = 0 at hw
      simp [show d (2 * i) = 0 by omega, show d (2 * i + 1) = 1 by omega,
        show d (2 * i + 2) = 1 by omega, show d (2 * i + 3) = 1 by omega,
        show d (2 * i + 4) = 1 by omega] at h
  · have h : 2 * ((j + 3) / 2) = j + 3 := by omega
    have hh := aligned d s hd hs _ (hc ((j + 3) / 2) (by omega))
    rw [h] at hh
    rcases hj with hj | hj
    · exact hh.1 hj.2.2.2
    · exact hh.2 hj.2.2.2

/-- A toggle between the outer bits forces the signed middle bit.
Here only the first three output positions are observed. -/
theorem signed_toggle (hd : ∀ i, d i ≤ 1) (hs : s = 1 ∨ s = -1)
    (hc : ∀ i, t ≤ 2 * i → correction d s i ∈ Set.Icc 0 1) :
    toggleLaw d s t := by
  intro i hi ht
  have h := hc i hi
  rw [Set.mem_Icc, correction, defect, state, state, show 2 * (i + 1) = 2 * i + 2 by omega] at h
  have h₀ := hd (2 * i)
  have h₁ := hd (2 * i + 1)
  have h₂ := hd (2 * i + 2)
  have h₃ := hd i
  unfold tag at h
  rcases hs with rfl | rfl <;> split_ifs at h <;> omega

end RokickiConstant.CrossBase.Sync

#print axioms RokickiConstant.CrossBase.Sync.no_four
#print axioms RokickiConstant.CrossBase.Sync.signed_toggle
