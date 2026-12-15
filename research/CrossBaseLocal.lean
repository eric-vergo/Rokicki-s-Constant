/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseLocalGrid
import research.CrossBaseLocalConverse

/-! # The signed rational-intercept criterion -/

namespace RokickiConstant.CrossBase.Sync

/-- Every rational admits a common phase for the doubled indices. -/
private theorem repunit (r : ℚ) :
    ∃ L > 0, ∃ A : ℤ, (2 : ℝ) ^ L * (2 ^ (2 * L) - 1) * r = A := by
  obtain ⟨L, hL, c, ⟨a, ha⟩, hc⟩ := rationalPhase_proof r
  obtain ⟨z, hz⟩ := hc L (dvd_refl _) le_rfl
  obtain ⟨u, hu⟩ := grid_mul_period ha 2
  rw [Nat.mul_comm L] at hu
  refine ⟨L, hL, u + (2 ^ (2 * L) - 1) * z, ?_⟩
  push_cast
  linear_combination hu + ((2 : ℝ) ^ (2 * L) - 1) * hz

/-- The test involves one source bit and five doubled bits. Both run
assumptions are used only in the forward direction. -/
theorem localLaw_proof : localLaw := by
  intro d s hd hs h₀ h₁
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨L, hL, hg⟩ := repunit r
    obtain ⟨w, hw, hp, he⟩ := grid hd hs h₀ h₁ hr hL hg
    exact ⟨w, L, L, hL, hw, hp, fun i hi ↦ he i (by omega)⟩
  · rintro ⟨w, N, L, hL, -, hp, he⟩
    obtain ⟨A, hA⟩ := periodic_correction hd hs hL (N := N) (fun i hi ↦ by
      rw [he _ (by omega), he i hi, hp i])
    exact ⟨A / ((4 : ℚ) ^ N * (4 ^ L - 1)), by simpa using hA⟩

end RokickiConstant.CrossBase.Sync

#print axioms RokickiConstant.CrossBase.Sync.localLaw_proof
