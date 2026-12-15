/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseOrbitExample
import research.CrossBaseOrbitBoundTargets

/-! # Signed orbit and period certificates for the two small prime factors -/

namespace RokickiConstant.CrossBase.Orbit

set_option maxHeartbeats 1400000 in
/-- For modulus 449 every candidate enters the open middle third
within the first twenty-four rotations. -/
theorem not_signedOrbit_449 : ¬ signedOrbit 449 := by
  have h : ∀ b : Fin 150, 0 < b.val → ∃ j : Fin 24,
      449 < 3 * (4 ^ j.val * b.val % 449) ∧ 3 * (4 ^ j.val * b.val % 449) < 898 := by
    decide +kernel
  rintro ⟨b, hb, hq, hs⟩
  obtain ⟨j, h₁, h₂⟩ := h ⟨b, by omega⟩ hb
  change 449 < 3 * (4 ^ j.val * b % 449) at h₁
  change 3 * (4 ^ j.val * b % 449) < 898 at h₂
  have := hs j.val
  omega

set_option maxHeartbeats 1200000 in
/-- Every small odd cofactor has a period fixing neither exceptional prime. -/
theorem cofactor_period {R : ℕ} (ho : Odd R) (hR : R < 50) :
    ∃ n, R ∣ 4 ^ n - 1 ∧ ¬ 193 ∣ 4 ^ n - 1 ∧ ¬ 449 ∣ 4 ^ n - 1 := by
  have h : ∀ m : Fin 25, ∃ n : Fin 50, 2 * m.val + 1 ∣ 4 ^ n.val - 1 ∧
      ¬ 193 ∣ 4 ^ n.val - 1 ∧ ¬ 449 ∣ 4 ^ n.val - 1 := by decide +kernel
  obtain ⟨m, hm⟩ := ho
  obtain ⟨n, hn⟩ := h ⟨m, by omega⟩
  exact ⟨n, by rw [hm]; exact hn⟩

end RokickiConstant.CrossBase.Orbit

#print axioms RokickiConstant.CrossBase.Orbit.not_signedOrbit_449
#print axioms RokickiConstant.CrossBase.Orbit.cofactor_period
