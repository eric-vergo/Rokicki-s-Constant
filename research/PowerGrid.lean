/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PowerGridTargets
import research.RootGridPrefix

/-! # Uniform grid exclusions via finite periods -/

open Filter Real
namespace RokickiConstant.Stammer

/-- Both sides of a grid point force a period. At integer points the
corresponding word is constant, so any positive period works. -/
theorem period_of_scaled_error {a : ℤ} {n q P L : ℕ}
    (hq : 0 < q) (hp : 0 < P) (hm : 2^P ≡ 1 [MOD q])
    (hclose : |q * (2:ℝ)^n * rokickiConstant - a| < 1 / (2:ℝ)^L) :
    ∀ i : ℕ, i + P < L → rokickiDigit (n+i+P) = rokickiDigit (n+i) := by
  intro i hi
  rw [Nat.add_assoc]
  by_cases ha : q ∣ a.natAbs
  · have hd : (q:ℤ) ∣ a := Int.natAbs_dvd_natAbs.mp (by simpa using ha)
    obtain ⟨b,rfl⟩ := hd
    have he : |(2:ℝ)^n * rokickiConstant - b| < 1 / (2:ℝ)^L := by
      push_cast at hclose
      rw [mul_assoc, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ) < q)] at hclose
      exact lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hq)) hclose
    have hf := rootGrid_constant_of_scaled_error he
    exact (hf _ hi).trans (hf i (by omega)).symm
  · have h₂ : q.Coprime 2 := by
      apply Nat.Coprime.symm
      apply (Nat.coprime_pow_left_iff hp _ _).mp
      exact hm.gcd_eq.trans (Nat.gcd_one_left q)
    have hf := rootGrid_prefix_of_scaled_error hq h₂ ha hclose
    rw [hf _ hi, hf i (by omega), rootGridPeriodLaw_proof a q P hq hp hm]

theorem powerGrid_of_digit (h : powerDigitLaw) : powerGridLaw := by
  filter_upwards [h] with n hn q P hq hp hm hs a
  exact le_of_not_gt fun he ↦ hs.not_ge (hn P hp (period_of_scaled_error hq hp hm he))

theorem proportionalGrid_of_digit (h : proportionalDigitLaw) : proportionalGridLaw := by
  intro δ hδ
  obtain ⟨C,hC,hh⟩ := h δ hδ
  refine ⟨C,hC,?_⟩
  filter_upwards [hh] with n hn q P hq hp hm hs a
  exact le_of_not_gt fun he ↦ hs.not_ge (hn P hp (period_of_scaled_error hq hp hm he))

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.powerGrid_of_digit
#print axioms RokickiConstant.Stammer.proportionalGrid_of_digit
