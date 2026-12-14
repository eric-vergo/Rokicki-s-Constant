/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RidoutBoundaryTargets

/-! # Unbounded integer exceptions to unrestricted numerator weighting -/

namespace RokickiConstant.ThirdGrid

theorem integerExceptions_proof : integerExceptions := by
  intro δ _
  have h : StrictMono (fun k : ℕ ↦ ((2^k : ℕ) : ℚ)) := by
    intro a b hab
    exact Nat.cast_lt.mpr (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) hab)
  apply (Set.infinite_range_of_injective h.injective).mono
  rintro _ ⟨k,rfl⟩
  have hp : (1:ℝ) ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  let n : ℕ := 2^k
  have hd : (n : ℚ).den = 1 := Rat.den_natCast _
  have ha : valuationEntry true (n : ℚ) = n := by simp [valuationEntry]
  refine ⟨hd, ha.symm ▸ (by unfold n; positivity : n ≠ 0), ?_⟩
  change |(1 : ℝ) - ((n : ℚ) : ℝ)| / (2 : ℝ) ^ (valuationEntry true n).factorization 2 <
    1 / ((n : ℚ).den : ℝ) ^ (2 + δ)
  rw [ha, hd, Rat.cast_natCast, Nat.cast_one, Real.one_rpow, div_one]
  unfold n
  rw [Nat.factorization_pow_self Nat.prime_two, Nat.cast_pow, Nat.cast_ofNat]
  rw [abs_of_nonpos (by linarith), div_lt_iff₀ (by positivity)]
  linarith

end RokickiConstant.ThirdGrid

#print axioms RokickiConstant.ThirdGrid.integerExceptions_proof
