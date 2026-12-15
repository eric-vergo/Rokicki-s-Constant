/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import Util.MaynardTao.BFT.Result
import research.GapModDyadic

/-! # The dyadic congruence obstruction on the prepared Lean 4.33 kernel

The local script assembles the portable project declarations in
`research.GapModDyadic` and imports the external theorem unchanged.
-/

open Filter MeasureTheory Real
namespace RokickiConstant.GapModel.MovingMod

theorem fixedClusters_proof : fixedClusters := by
  intro k
  obtain ⟨H,_,h⟩ := MaynardBFT.consecutive_primes (k+1) (by omega)
  refine ⟨H,fun N ↦ ?_⟩
  obtain ⟨n,hn,_,hw⟩ := h 1 one_pos 1 (by decide) N
  rw [one_mul,show n+(k+1)-1 = n+k by omega] at hw
  exact ⟨n,hn,hw⟩

/-- Unrestricted edit count. The exponent can increase by one bit at
each step. The displacement multiple may depend on the sequence. -/
theorem binary_grid_volume_zero (a : ℕ → ℕ) (ha : Monotone a) (hd : ∀ i, a (i+1) ≤ a i+1)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in atTop, log i ≤ C * binaryGrid a i) :
    volume {y | ∃ x : ℕ → ℕ, StrictMono x ∧ HasSum (term x) y ∧
      (∀ᶠ i : ℕ in atTop, x i ≡ primes i [MOD binaryGrid a i]) ∧
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ i : ℕ in atTop, |(x i:ℝ)-primes i| ≤ A*log i} = 0 :=
  binaryGridLaw_proof fixedClusters_proof a ha hd h

#print axioms MaynardBFT.consecutive_primes
#print axioms fixedClusters_proof
#print axioms gridBoundLaw_proof
#print axioms binaryGridLaw_proof
#print axioms binary_grid_volume_zero

end RokickiConstant.GapModel.MovingMod
